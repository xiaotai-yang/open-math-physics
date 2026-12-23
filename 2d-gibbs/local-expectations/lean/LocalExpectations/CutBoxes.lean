import LocalExpectations.FilterLocality
import GibbsDepth.OrientedBase

/-!
# Cutting the thermal amplitude at the boundary of a box (Section 6.2)

**The exact amplitude.** The restoration in GibbsDepth (Restoration.lean) adds the terms of an interaction
one after the other. The torus is divided into tiles of the levels `j = 0, …, p`, with sides `l_j = G.side j`
and `r_j ≤ l_j < M r_j` for the lengths `r_j = G.len j`. The stage of a term is the first level at which one
tile contains it, and the terms are added in the order of their stages. This gives a unitary
`U = G.Uamp H G.p` and an invertible matrix `V = G.Vamp H G.p` with `U e^{-K/2} = S₀ V`, where `S₀` is the
Gibbs root of the terms inside the cells, the tiles of level `0`. For every operator `Y` this gives

  `e^{K/2} (U† Y U) e^{-K/2} = R⁻¹ Y R`,  `R = S₀ V`  (`exactAmp`, `rootConj_part`).

So the conjugation `θ` of an operator of the form `U† Y U` is a similarity of `Y` by `R`.

**The exact identity (50).** Let `Q` be a union of tiles of level `j`. Remove the terms that cross the
boundary of `Q`. They have stages after `j`. If `Y` acts on `Q`, then

  `R⁻¹ Y R = P⁻¹ (R_Q⁻¹ Y R_Q) P`,  `P = V(cut)⁻¹ V`  (`exact_conj_cut`),

where `R_Q` is the amplitude of the terms in `Q`. There is no error, and nothing depends on the volume. The
same holds for the unitary factors (`unitary_conj_cut`).

**The ratio is almost local.** We only compare the boxes `Q_j = tileBox G x j` and `Q_{j+1}`, whose sides are
comparable to `l_j`. In `P` all steps of stages up to `j` cancel (`ampInv_mul_amp`). The later steps in
`Q_{j+1}` have total strength `O(b l_j)`, the length of a boundary, so `P` costs `e^{O(b l_j)}`. Up to errors
`e^{-c r_j log r_j}` the later steps can be replaced by the steps of the comparison level `j`. These only use
the terms in a ball of radius `r_j / 100`. After the replacement `P` only acts near the boundary of `Q_j`
(`factor_cutRatio`, with the structure `Factor`).

**The parts of a filter.** Let `B_j` be a filter for the terms in `Q_j` (for the largest `j` these are all
terms), and `Y_j = U_j B_j U_j†` with the unitary `U_j` for these terms. The parts are `D_0 = U† Y_0 U` and
`D_{j+1} = U† (Y_{j+1} - Y_j) U` (`filterPart`). They sum to the filter of `K`, and `U D_j U†` acts on `Q_j`.
* In the first norm `D_{j+1}` is the difference of `B_{j+1}` and of `B_j` after a similarity by the unitary
  ratio (`part_first`).
* In the second norm `θ(D_{j+1})` is reduced by the exact identity to the box `Q_{j+2}` at the cost
  `e^{O(b l_j)}`, and there to the difference of `θ_{j+1}(B_{j+1})` and `θ_j(B_j)`. Beyond `Q_{j+2}` each
  further box changes the norm only by a factor close to one, because the operator stays far inside
  (`chain_le`, `part_second`).

The input is that `B_j`, `B_{j+1}` are close to one filter that acts in the ball of radius `1000 l_j`
(`Close`), and the same for `θ_j(B_j)`, `θ_{j+1}(B_{j+1})`. The sizes `N` can be any norms with the properties
in `Size`.
-/

noncomputable section
open Matrix Finset GibbsDepth GibbsDepth.Restoration GibbsDepth.Schedule
open scoped Matrix.Norms.L2Operator

namespace LocalExpectations.LocalFilter

variable {L r₀ : ℕ} [NeZero L] (G : Scales L r₀) {q : ℕ} {b : ℝ}

/-! ### The steps of late stages -/

section Late
variable (H H' : Interaction L q r₀ b) {ν : ℝ → ℂ} (hν : RapidKernel ν)

/-- The product of the steps of the terms of stages after `i`, at comparison level `k`. -/
def lateProd (i k : ℕ) : Op (Site L) q := gprod ((G.late i).map (G.stepGate H hν k))

/-- Its inverse. -/
def lateInv (i k : ℕ) : Op (Site L) q := ginv ((G.late i).map (G.stepGate H hν k))

/-- The product of the steps of the terms of stages up to `i`, which are exact at comparison level `i`. -/
def earlyProd (i : ℕ) : Op (Site L) q :=
  gprod ((G.order.filter fun Z => decide (G.lev Z ≤ i)).map (G.stepGate H hν i))

/-- Its inverse. -/
def earlyInv (i : ℕ) : Op (Site L) q :=
  ginv ((G.order.filter fun Z => decide (G.lev Z ≤ i)).map (G.stepGate H hν i))

theorem lateProd_mul_inv (i k : ℕ) : lateProd G H hν i k * lateInv G H hν i k = 1 := gprod_mul_ginv _
theorem lateInv_mul_prod (i k : ℕ) : lateInv G H hν i k * lateProd G H hν i k = 1 := ginv_mul_gprod _
theorem earlyProd_mul_inv (i : ℕ) : earlyProd G H hν i * earlyInv G H hν i = 1 := gprod_mul_ginv _
theorem earlyInv_mul_prod (i : ℕ) : earlyInv G H hν i * earlyProd G H hν i = 1 := ginv_mul_gprod _

/-- The step of a term is the same at all comparison levels from its stage on. -/
theorem stepGate_of_le {i k : ℕ} (hik : i ≤ k) {Z : Finset (Site L)} (h : G.lev Z ≤ i) :
    G.stepGate H hν k Z = G.stepGate H hν i Z := by
  induction k, hik using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [G.stepGate_succ H hν (h.trans hk), ih]

theorem amp_eq {i k : ℕ} (hik : i ≤ k) :
    G.amp H hν k = earlyProd G H hν i * lateProd G H hν i k := by
  rw [Scales.amp, G.order_eq_append i, List.map_append, gprod_append]
  congr 1
  refine congrArg gprod (List.map_congr_left fun Z hZ => ?_)
  exact stepGate_of_le G H hν hik (of_decide_eq_true (List.mem_filter.mp hZ).2)

theorem ampInv_eq {i k : ℕ} (hik : i ≤ k) :
    G.ampInv H hν k = lateInv G H hν i k * earlyInv G H hν i := by
  rw [Scales.ampInv, G.order_eq_append i, List.map_append, ginv_append]
  congr 1
  refine congrArg ginv (List.map_congr_left fun Z hZ => ?_)
  exact stepGate_of_le G H hν hik (of_decide_eq_true (List.mem_filter.mp hZ).2)

variable {H H'} in
/-- The restricted Hamiltonian of a step only depends on the terms in its region. -/
theorem ham_congr {j : ℕ} {Z : Finset (Site L)}
    (h : ∀ Y ∈ G.present Z, Y ⊆ G.region j Z → H'.term Y = H.term Y) : G.ham H' j Z = G.ham H j Z := by
  rw [Scales.ham, Scales.ham]
  exact sum_congr rfl fun Y hY => h Y (mem_filter.mp hY).1 (mem_filter.mp hY).2

variable {H H'} in
/-- A step only depends on the terms in its region. -/
theorem stepGate_op_congr {j : ℕ} {Z : Finset (Site L)}
    (h : ∀ Y, Y ∈ G.present Z ∨ Y = Z → Y ⊆ G.region j Z → H'.term Y = H.term Y)
    (hZ : DiamLE Z r₀) : (G.stepGate H' hν j Z).op = (G.stepGate H hν j Z).op := by
  have e : G.gen H' ν j Z = G.gen H ν j Z := by
    rw [Scales.gen, Scales.gen, ham_congr G fun Y hY hYr => h Y (Or.inl hY) hYr,
      h Z (Or.inr rfl) (G.subset_region j hZ)]
  change prop _ 1 = prop _ 1
  rw [e]

variable {H H'} in
/-- Two interactions with the same terms of stages up to `i` have the same early steps. -/
theorem early_congr {i : ℕ} (h : ∀ Z, G.lev Z ≤ i → H'.term Z = H.term Z) :
    earlyProd G H' hν i = earlyProd G H hν i ∧ earlyInv G H' hν i = earlyInv G H hν i := by
  have key : ∀ Z ∈ G.order.filter fun Z => decide (G.lev Z ≤ i),
      (G.stepGate H' hν i Z).op = (G.stepGate H hν i Z).op := fun Z hZ => by
    obtain ⟨h₁, h₂⟩ := List.mem_filter.mp hZ
    have h₂ : G.lev Z ≤ i := of_decide_eq_true h₂
    refine stepGate_op_congr G hν (fun Y hY _ => h Y ?_) (G.mem_order.mp h₁).2
    rcases hY with hY | rfl
    · exact (G.lev_le_of_mem_present h₁ hY).trans h₂
    · exact h₂
  exact ⟨gprod_map_congr key, ginv_map_congr key⟩

variable {H H'} in
/-- The ratio of the exact products only contains the steps of late stages. -/
theorem ampInv_mul_amp {i : ℕ} (hi : i ≤ G.p) (h : ∀ Z, G.lev Z ≤ i → H'.term Z = H.term Z) :
    G.ampInv H' hν G.p * G.amp H hν G.p = lateInv G H' hν i G.p * lateProd G H hν i G.p := by
  rw [ampInv_eq G H' hν hi, amp_eq G H hν hi, (early_congr G hν h).2]
  calc _ = lateInv G H' hν i G.p * (earlyInv G H hν i * earlyProd G H hν i) * lateProd G H hν i G.p := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [earlyInv_mul_prod, Matrix.mul_one]

/-! #### Costs -/

theorem lateNorm_le (i k : ℕ) {Λ : ℝ} (hΛ : ((G.late i).map fun Z => ‖H.term Z‖).sum ≤ Λ) :
    ‖lateProd G H hν i k‖ ≤ Real.exp (flowConst * Λ) ∧ ‖lateInv G H hν i k‖ ≤ Real.exp (flowConst * Λ) := by
  have h : ∀ Z ∈ G.late i, (G.stepGate H hν k Z).CostLE (flowConst * ‖H.term Z‖) := fun Z _ =>
    G.stepGate_costLE H hν k Z
  have h₁ : ((G.late i).map fun Z => flowConst * ‖H.term Z‖).sum ≤ flowConst * Λ := by
    rw [List.sum_map_mul_left]
    exact mul_le_mul_of_nonneg_left hΛ flowConst_nonneg
  exact ⟨(norm_gprod_map_le_exp h).trans (Real.exp_le_exp.mpr h₁),
    (norm_ginv_map_le_exp h).trans (Real.exp_le_exp.mpr h₁)⟩

theorem propList_late (l : List (Finset (Site L))) (k : ℕ) :
    propList (l.map (G.gen H ν k)) = gprod (l.map (G.stepGate H hν k)) := by
  rw [propList, gprod, List.map_map, List.map_map]; rfl

theorem propListInv_late (l : List (Finset (Site L))) (k : ℕ) :
    propListInv (l.map (G.gen H ν k)) = ginv (l.map (G.stepGate H hν k)) := by
  rw [propListInv, ginv, ← List.map_reverse, ← List.map_reverse, List.map_map, List.map_map]; rfl

/-- The norm of a product of five matrices. -/
theorem norm_sandwich_le {n : Type*} [Fintype n] [DecidableEq n] {A B D B' A' : Matrix n n ℂ} {a β d : ℝ}
    (hA : ‖A‖ ≤ a) (hB : ‖B‖ ≤ β) (hD : ‖D‖ ≤ d) (hB' : ‖B'‖ ≤ β) (hA' : ‖A'‖ ≤ a) :
    ‖A * B * D * B' * A'‖ ≤ a * β * d * (β * a) := by
  have ha := (norm_nonneg _).trans hA
  have hβ := (norm_nonneg _).trans hB
  have hd := (norm_nonneg _).trans hD
  rw [Matrix.mul_assoc _ B' A']
  refine (norm_mul_le _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))
  · refine (norm_mul_le _ _).trans (mul_le_mul ?_ hD (norm_nonneg _) (by positivity))
    exact (norm_mul_le _ _).trans (mul_le_mul hA hB (norm_nonneg _) ha)
  · exact (norm_mul_le _ _).trans (mul_le_mul hB' hA' (norm_nonneg _) hβ)

/-- The numbers in the next theorem. -/
theorem late_error_aux {κ t S Λ d : ℝ} (hκ : 0 ≤ κ) (hS : 0 ≤ S) (h : t + S ≤ Λ) (hd : 0 ≤ d) :
    Real.exp (κ * S) * Real.exp (2 * (κ * t)) * d * (Real.exp (2 * (κ * t)) * Real.exp (κ * S)) ≤
      Real.exp (4 * (κ * Λ)) * d := by
  have e : Real.exp (κ * S) * Real.exp (2 * (κ * t)) * d * (Real.exp (2 * (κ * t)) * Real.exp (κ * S)) =
      Real.exp (κ * S + 2 * (κ * t) + (2 * (κ * t) + κ * S)) * d := by
    rw [Real.exp_add, Real.exp_add, Real.exp_add]; ring
  rw [e]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hd
  nlinarith [mul_le_mul_of_nonneg_left h hκ, mul_nonneg hκ hS]

/-- **The error of a comparison level.** The generators of the late steps at the levels `p` and `i` differ by
at most `‖P_Z‖ δ`, and the late terms have total strength at most `Λ`. -/
theorem late_error (i k : ℕ) {Λ δ : ℝ} (hδ : 0 ≤ δ)
    (hΛ : ((G.late i).map fun Z => ‖H.term Z‖).sum ≤ Λ)
    (h : ∀ Z ∈ G.late i, ∀ w ∈ Set.Icc (0 : ℝ) 1, ‖G.gen H ν k Z w - G.gen H ν i Z w‖ ≤ ‖H.term Z‖ * δ) :
    ‖lateInv G H hν i i * lateProd G H hν i k - 1‖ ≤ Real.exp (Real.exp (4 * (flowConst * Λ)) * (Λ * δ)) - 1 ∧
      ‖lateInv G H hν i k * lateProd G H hν i i - 1‖ ≤
        Real.exp (Real.exp (4 * (flowConst * Λ)) * (Λ * δ)) - 1 := by
  have hκ := flowConst_nonneg
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hgen : ∀ Z, ∀ s ∈ Set.Icc (0 : ℝ) 1, MatNorm.op _ (G.gen H ν i Z s) ≤ flowConst * ‖H.term Z‖ :=
    fun Z s _ => norm_flowGen_le_const hν (G.pathHam_isHermitian H i Z s) (H.term Z)
  have key := RegularAmplitude.propagator_sum_le (MatNorm.op (Word (Site L) q)) (G.late i)
    (A := G.gen H ν k) (B := G.gen H ν i) (G.continuous_gen H hν k) (G.continuous_gen H hν i)
    (G := 1) (Gi := 1) (Matrix.mul_one 1)
    (ε := fun Z => Real.exp (4 * (flowConst * Λ)) * (‖H.term Z‖ * δ)) fun l₁ Z l₂ e w hw => by
      have hZ : Z ∈ G.late i := by rw [e]; simp
      -- the later steps
      have hs : ‖H.term Z‖ + (l₂.map fun Y => ‖H.term Y‖).sum ≤ Λ := by
        refine le_trans ?_ hΛ
        rw [e, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
        have : 0 ≤ (l₁.map fun Y => ‖H.term Y‖).sum :=
          List.sum_nonneg fun x hx => by obtain ⟨Y, -, rfl⟩ := List.mem_map.mp hx; exact norm_nonneg _
        linarith
      have hc : ∀ Y ∈ l₂, (G.stepGate H hν i Y).CostLE (flowConst * ‖H.term Y‖) := fun Y _ =>
        G.stepGate_costLE H hν i Y
      have a₁ : ‖propList (l₂.map (G.gen H ν i))‖ ≤
          Real.exp (flowConst * (l₂.map fun Y => ‖H.term Y‖).sum) := by
        rw [propList_late G H hν, ← List.sum_map_mul_left]
        exact norm_gprod_map_le_exp hc
      have a₂ : ‖propListInv (l₂.map (G.gen H ν i))‖ ≤
          Real.exp (flowConst * (l₂.map fun Y => ‖H.term Y‖).sum) := by
        rw [propListInv_late G H hν, ← List.sum_map_mul_left]
        exact norm_ginv_map_le_exp hc
      have c := G.continuous_gen H hν i Z
      have b₁ : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
          ‖propInv (G.gen H ν i Z) u * prop (G.gen H ν i Z) v‖ ≤ Real.exp (2 * (flowConst * ‖H.term Z‖)) :=
        fun u hu v hv => by
          rw [two_mul, Real.exp_add]
          exact (norm_mul_le _ _).trans (mul_le_mul (propInv_le_of_mem _ c (hgen Z) hu)
            (prop_le_of_mem _ c (hgen Z) hv) (norm_nonneg _) (Real.exp_pos _).le)
      have hd := h Z hZ w hw
      rw [MatNorm.op_apply, Matrix.one_mul, Matrix.mul_one]
      refine (norm_sandwich_le a₂ (b₁ 1 h1 w hw) hd (b₁ w hw 1 h1) a₁).trans ?_
      set S := (l₂.map fun Y => ‖H.term Y‖).sum
      have h0 : 0 ≤ S := List.sum_nonneg fun x hx => by
        obtain ⟨Y, -, rfl⟩ := List.mem_map.mp hx; exact norm_nonneg _
      exact late_error_aux hκ h0 hs (mul_nonneg (norm_nonneg _) hδ)
  have hsum : ((G.late i).map fun Z => Real.exp (4 * (flowConst * Λ)) * (‖H.term Z‖ * δ)).sum ≤
      Real.exp (4 * (flowConst * Λ)) * (Λ * δ) := by
    rw [List.sum_map_mul_left, List.sum_map_mul_right]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hΛ hδ) (Real.exp_pos _).le
  have hsum' := sub_le_sub_right (Real.exp_le_exp.mpr hsum) 1
  simp only [MatNorm.op_apply, Matrix.one_mul, Matrix.mul_one, propList_late G H hν,
    propListInv_late G H hν] at key
  exact ⟨key.2.trans hsum', key.1.trans hsum'⟩

end Late

/-! ### Gibbs roots and their inverses -/

section Roots
variable {n : Type*} [Fintype n] [DecidableEq n] {A B Y : Matrix n n ℂ}

theorem gibbsRoot_add (h : Commute A B) :
    GibbsDepth.gibbsRoot (A + B) = GibbsDepth.gibbsRoot A * GibbsDepth.gibbsRoot B := by
  rw [GibbsDepth.gibbsRoot, smul_add, Matrix.exp_add_of_commute _ _ ((h.smul_left _).smul_right _)]
  rfl

theorem gibbsRoot_mul_neg (A : Matrix n n ℂ) :
    GibbsDepth.gibbsRoot A * GibbsDepth.gibbsRoot (-A) = 1 := by
  rw [← gibbsRoot_add (Commute.refl A).neg_right, add_neg_cancel, GibbsDepth.gibbsRoot, smul_zero,
    NormedSpace.exp_zero]

theorem gibbsRoot_neg_mul (A : Matrix n n ℂ) :
    GibbsDepth.gibbsRoot (-A) * GibbsDepth.gibbsRoot A = 1 := mul_eq_one_comm.mp (gibbsRoot_mul_neg A)

theorem gibbsRoot_commute (h : Commute A Y) : Commute (GibbsDepth.gibbsRoot A) Y :=
  ((h.smul_left _).symm.exp_right).symm

/-- A part of the Hamiltonian that commutes with everything else drops out of a similarity. -/
theorem gibbsRoot_conj_add (hAB : Commute A B) (hBY : Commute B Y) :
    GibbsDepth.gibbsRoot (-(A + B)) * Y * GibbsDepth.gibbsRoot (A + B) =
      GibbsDepth.gibbsRoot (-A) * Y * GibbsDepth.gibbsRoot A := by
  have h₁ : GibbsDepth.gibbsRoot (-(A + B)) = GibbsDepth.gibbsRoot (-A) * GibbsDepth.gibbsRoot (-B) := by
    rw [neg_add, gibbsRoot_add hAB.neg_left.neg_right]
  have h₂ : GibbsDepth.gibbsRoot (A + B) = GibbsDepth.gibbsRoot B * GibbsDepth.gibbsRoot A := by
    rw [add_comm, gibbsRoot_add hAB.symm]
  rw [h₁, h₂]
  calc _ = GibbsDepth.gibbsRoot (-A) * (GibbsDepth.gibbsRoot (-B) * (Y * GibbsDepth.gibbsRoot B)) *
        GibbsDepth.gibbsRoot A := by simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [← (gibbsRoot_commute hBY).eq, ← Matrix.mul_assoc (GibbsDepth.gibbsRoot (-B)), gibbsRoot_neg_mul,
          Matrix.one_mul]

end Roots

section Supports
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {W : Finset V}

theorem supportedOn_gibbsRoot {A : Op V q} (h : SupportedOn W A) :
    SupportedOn W (GibbsDepth.gibbsRoot A) := (h.smul _).exp

/-- Gates that lie in a set or miss it do not enlarge the set. -/
theorem cone_subset_self {l : List (Gate V q)} (h : ∀ g ∈ l, g.supp ⊆ W ∨ Disjoint g.supp W) :
    cone l W ⊆ W := by
  rw [cone_subset_iff]
  refine ⟨Subset.rfl, fun g hg => ?_⟩
  induction l with
  | nil => simp [hit] at hg
  | cons g' l ih =>
    have ih := ih fun g hg => h g (List.mem_cons_of_mem _ hg)
    by_cases hd : Disjoint g'.supp W
    · rw [hit_cons_of_disjoint hd] at hg
      exact ih hg
    · have h₁ := (h g' List.mem_cons_self).resolve_right hd
      rw [hit_cons_of_not_disjoint hd, union_eq_left.mpr h₁] at hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact h₁
      · exact ih hg

theorem supportedOn_conj_self {l : List (Gate V q)} (h : ∀ g ∈ l, g.supp ⊆ W ∨ Disjoint g.supp W)
    {X : Op V q} (hX : SupportedOn W X) : SupportedOn W (ginv l * X * gprod l) :=
  (supportedOn_conj l hX).mono (cone_subset_self h)

end Supports

/-! ### The exact amplitude of an interaction -/

theorem interaction_ext {H H' : Interaction L q r₀ b} (h : ∀ Z, H.term Z = H'.term Z) : H = H' := by
  cases H; cases H'
  congr
  exact funext h

section Exact
variable (H : Interaction L q r₀ b)

/-- **The exact amplitude** `U e^{-K/2} = S(0) V` of an interaction. -/
def exactAmp : Op (Site L) q := G.cellRoot H * G.Vamp H G.p

/-- Its inverse. -/
def exactInv : Op (Site L) q := G.Vinv H G.p * GibbsDepth.gibbsRoot (-G.cellHam H)

theorem exactInv_mul_amp : exactInv G H * exactAmp G H = 1 := by
  rw [exactAmp, exactInv, Scales.cellRoot]
  calc _ = G.Vinv H G.p * (GibbsDepth.gibbsRoot (-G.cellHam H) * GibbsDepth.gibbsRoot (G.cellHam H)) *
        G.Vamp H G.p := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [gibbsRoot_neg_mul, Matrix.mul_one, G.Vinv_mul_Vamp]

theorem exactAmp_eq : exactAmp G H = G.Uamp H G.p * GibbsDepth.gibbsRoot H.energy := (G.exact_relation H).symm

theorem exactInv_eq : exactInv G H = GibbsDepth.gibbsRoot (-H.energy) * (G.Uamp H G.p)ᴴ := by
  have h₁ : exactAmp G H * (GibbsDepth.gibbsRoot (-H.energy) * (G.Uamp H G.p)ᴴ) = 1 := by
    rw [exactAmp_eq]
    calc _ = G.Uamp H G.p * (GibbsDepth.gibbsRoot H.energy * GibbsDepth.gibbsRoot (-H.energy)) *
          (G.Uamp H G.p)ᴴ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [gibbsRoot_mul_neg, Matrix.mul_one]; exact (G.Uamp_mem_unitary H G.p).2
  calc exactInv G H =
        exactInv G H * (exactAmp G H * (GibbsDepth.gibbsRoot (-H.energy) * (G.Uamp H G.p)ᴴ)) := by
        rw [h₁, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, exactInv_mul_amp, Matrix.one_mul]

/-- The similarity by the exact amplitude is the similarity by `e^{-K/2}` in the rotated frame. -/
theorem exactInv_conj (X : Op (Site L) q) :
    exactInv G H * (G.Uamp H G.p * X * (G.Uamp H G.p)ᴴ) * exactAmp G H =
      GibbsDepth.gibbsRoot (-H.energy) * X * GibbsDepth.gibbsRoot H.energy := by
  have h : (G.Uamp H G.p)ᴴ * G.Uamp H G.p = 1 := (G.Uamp_mem_unitary H G.p).1
  rw [exactInv_eq, exactAmp_eq]
  calc _ = GibbsDepth.gibbsRoot (-H.energy) * ((G.Uamp H G.p)ᴴ * G.Uamp H G.p) * X *
        ((G.Uamp H G.p)ᴴ * G.Uamp H G.p) * GibbsDepth.gibbsRoot H.energy := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, Matrix.mul_one, Matrix.mul_one]

variable {ν : ℝ → ℂ} (hν : RapidKernel ν)

/-- The exact products are the products of a gate rule. -/
theorem exactRule_prod : (G.schedule.exactRule hν).prod (G.ops H) = G.amp H hν G.p ∧
    (G.schedule.exactRule hν).prodInv (G.ops H) = G.ampInv H hν G.p := by
  have h : G.order.map ((G.patches.work (G.ops H)).genEx ν) = G.order.map (G.gen H ν G.p) :=
    List.map_congr_left fun Z hZ => G.stepGen_exact H ν hZ (G.lev_le_top Z)
  constructor
  · rw [G.patches.exactRule_prod]
    exact (congrArg propList h).trans (propList_late G H hν _ _)
  · rw [G.patches.exactRule_prodInv]
    exact (congrArg propListInv h).trans (propListInv_late G H hν _ _)

variable {Q : Finset (Site L)}

/-- **Separate pieces.** If every nonzero term lies in `Q` or misses `Q`, an operator on `Q` only sees the
terms in `Q`. -/
theorem amp_conj_keep (h : ∀ Z, H.term Z ≠ 0 → Z ⊆ Q ∨ Disjoint Z Q) {X : Op (Site L) q}
    (hX : SupportedOn Q X) :
    G.amp H hν G.p * X * G.ampInv H hν G.p =
        G.amp (H.only fun Z => Z ⊆ Q) hν G.p * X * G.ampInv (H.only fun Z => Z ⊆ Q) hν G.p ∧
      G.ampInv H hν G.p * X * G.amp H hν G.p =
        G.ampInv (H.only fun Z => Z ⊆ Q) hν G.p * X * G.amp (H.only fun Z => Z ⊆ Q) hν G.p := by
  have key := OrientedBase.conj_keep (k := G.ops H) (A := fun Z => Z ⊆ Q) (X := Q) (Y := Qᶜ)
    (G.schedule.exactRule hν) disjoint_compl_right (fun Z _ h₀ => by
      by_cases h₁ : Z ⊆ Q
      · exact Or.inl ⟨h₁, h₁⟩
      · exact Or.inr ⟨h₁, fun x hx => mem_compl.mpr fun hx' =>
          disjoint_left.mp ((h Z h₀).resolve_left h₁) hx hx'⟩) hX
  rw [← G.ops_only, (exactRule_prod G H hν).1, (exactRule_prod G H hν).2,
    (exactRule_prod G _ hν).1, (exactRule_prod G _ hν).2] at key
  exact key

/-- The Hamiltonian of the cells splits. -/
theorem cellHam_split (h : ∀ Z, H.term Z ≠ 0 → Z ⊆ Q ∨ Disjoint Z Q) :
    ∃ B, G.cellHam H = G.cellHam (H.only fun Z => Z ⊆ Q) + B ∧
      SupportedOn Q (G.cellHam (H.only fun Z => Z ⊆ Q)) ∧ SupportedOn Qᶜ B := by
  refine ⟨∑ Z ∈ G.internal, if Z ⊆ Q then 0 else H.term Z, ?_, ?_, ?_⟩
  · rw [Scales.cellHam, Scales.cellHam, ← sum_add_distrib]
    refine sum_congr rfl fun Z _ => ?_
    by_cases h₁ : Z ⊆ Q
    · rw [Interaction.only_term_of_pos (A := fun Z => Z ⊆ Q) h₁, if_pos h₁, add_zero]
    · rw [Interaction.only_term_of_neg (A := fun Z => Z ⊆ Q) h₁, if_neg h₁, zero_add]
  · refine SupportedOn.sum fun Z _ => ?_
    by_cases h₁ : Z ⊆ Q
    · exact ((H.only fun Z => Z ⊆ Q).support Z).mono h₁
    · rw [Interaction.only_term_of_neg (A := fun Z => Z ⊆ Q) h₁]; exact supportedOn_zero _
  · refine SupportedOn.sum fun Z _ => ?_
    split_ifs with h₁
    · exact supportedOn_zero _
    · by_cases h₀ : H.term Z = 0
      · rw [h₀]; exact supportedOn_zero _
      · exact (H.support Z).compl_of_disjoint ((h Z h₀).resolve_left h₁)

theorem cellRoot_conj_keep (h : ∀ Z, H.term Z ≠ 0 → Z ⊆ Q ∨ Disjoint Z Q) {X : Op (Site L) q}
    (hX : SupportedOn Q X) :
    GibbsDepth.gibbsRoot (-G.cellHam H) * X * G.cellRoot H =
        GibbsDepth.gibbsRoot (-G.cellHam (H.only fun Z => Z ⊆ Q)) * X *
          G.cellRoot (H.only fun Z => Z ⊆ Q) ∧
      SupportedOn Q (GibbsDepth.gibbsRoot (-G.cellHam H) * X * G.cellRoot H) := by
  obtain ⟨B, h₁, h₂, h₃⟩ := cellHam_split G H h
  have e : GibbsDepth.gibbsRoot (-G.cellHam H) * X * G.cellRoot H =
      GibbsDepth.gibbsRoot (-G.cellHam (H.only fun Z => Z ⊆ Q)) * X *
        G.cellRoot (H.only fun Z => Z ⊆ Q) := by
    rw [Scales.cellRoot, Scales.cellRoot, h₁]
    exact gibbsRoot_conj_add (h₂.commute h₃ disjoint_compl_right) (h₃.commute hX disjoint_compl_left)
  exact ⟨e, e ▸ ((supportedOn_gibbsRoot h₂.neg).mul hX).mul (supportedOn_gibbsRoot h₂)⟩

/-- **Separate pieces, for the exact amplitude.** -/
theorem exact_conj_keep (h : ∀ Z, H.term Z ≠ 0 → Z ⊆ Q ∨ Disjoint Z Q) {X : Op (Site L) q}
    (hX : SupportedOn Q X) :
    exactInv G H * X * exactAmp G H =
      exactInv G (H.only fun Z => Z ⊆ Q) * X * exactAmp G (H.only fun Z => Z ⊆ Q) := by
  obtain ⟨h₁, h₂⟩ := cellRoot_conj_keep G H h hX
  have e : ∀ H' : Interaction L q r₀ b, exactInv G H' * X * exactAmp G H' = G.ampInv H' rapid_F G.p *
      (GibbsDepth.gibbsRoot (-G.cellHam H') * X * G.cellRoot H') * G.amp H' rapid_F G.p := fun H' => by
    rw [exactInv, exactAmp, G.Vinv_eq, G.Vamp_eq]; simp only [Matrix.mul_assoc]
  rw [e, e, (amp_conj_keep G H rapid_F h h₂).2, h₁]

/-- The products for the terms in `Q` act in `Q`. -/
theorem supportedOn_amp_keep :
    SupportedOn Q (G.amp (H.only fun Z => Z ⊆ Q) hν G.p) ∧
      SupportedOn Q (G.ampInv (H.only fun Z => Z ⊆ Q) hν G.p) := by
  have h : SupportedOn Q (G.amp (H.only fun Z => Z ⊆ Q) hν G.p) := by
    rw [← (exactRule_prod G _ hν).1]
    refine GateRule.supportedOn_prod fun Z _ h₀ => by_contra fun h₁ => h₀ ?_
    exact Interaction.only_term_of_neg (H := H) (A := fun Z => Z ⊆ Q) h₁
  exact ⟨h, h.of_mul_eq_one (gprod_mul_ginv _)⟩

end Exact

/-! ### The exact identity for a cut -/

section Cut
variable {H H' : Interaction L q r₀ b} {i : ℕ} {Q : Finset (Site L)}

theorem cellHam_congr (h : ∀ Z, G.lev Z ≤ i → H'.term Z = H.term Z) : G.cellHam H' = G.cellHam H :=
  sum_congr rfl fun Z hZ => h Z ((G.mem_internal.mp hZ).le.trans (Nat.zero_le i))

/-- The ratio of the exact products of two interactions. -/
def cutRatio (H' H : Interaction L q r₀ b) {ν : ℝ → ℂ} (hν : RapidKernel ν) : Op (Site L) q :=
  G.ampInv H' hν G.p * G.amp H hν G.p

theorem cutRatio_mul (H H' : Interaction L q r₀ b) {ν : ℝ → ℂ} (hν : RapidKernel ν) :
    cutRatio G H' H hν * cutRatio G H H' hν = 1 := by
  rw [cutRatio, cutRatio]
  calc _ = G.ampInv H' hν G.p * (G.amp H hν G.p * G.ampInv H hν G.p) * G.amp H' hν G.p := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [show G.amp H hν G.p * G.ampInv H hν G.p = 1 from gprod_mul_ginv _, Matrix.mul_one]
        exact ginv_mul_gprod _

/-- **The exact identity (50).** Let `H'` contain the terms of `H` except some of stages after `i`, and let
all its terms lie in `Q` or miss `Q`. For an operator on `Q`, the similarities by the exact amplitudes of `H`
and of the terms of `H'` in `Q` differ by the ratio of the right factors. -/
theorem exact_conj_cut (h : ∀ Z, G.lev Z ≤ i → H'.term Z = H.term Z)
    (h' : ∀ Z, H'.term Z ≠ 0 → Z ⊆ Q ∨ Disjoint Z Q) {X : Op (Site L) q} (hX : SupportedOn Q X) :
    exactInv G H * X * exactAmp G H = cutRatio G H H' rapid_F *
      (exactInv G (H'.only fun Z => Z ⊆ Q) * X * exactAmp G (H'.only fun Z => Z ⊆ Q)) *
        cutRatio G H' H rapid_F := by
  rw [← exact_conj_keep G H' h' hX]
  have h₁ : G.amp H' rapid_F G.p * G.ampInv H' rapid_F G.p = 1 := gprod_mul_ginv _
  simp only [exactInv, exactAmp, G.Vinv_eq, G.Vamp_eq, Scales.cellRoot, cellHam_congr G h, cutRatio]
  calc _ = G.ampInv H rapid_F G.p * (1 * GibbsDepth.gibbsRoot (-G.cellHam H) * X *
        GibbsDepth.gibbsRoot (G.cellHam H) * 1) * G.amp H rapid_F G.p := by
        rw [Matrix.one_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [← h₁]; simp only [Matrix.mul_assoc]

/-- The same for the unitary factors. -/
theorem unitary_conj_cut (h' : ∀ Z, H'.term Z ≠ 0 → Z ⊆ Q ∨ Disjoint Z Q) {X : Op (Site L) q}
    (hX : SupportedOn Q X) :
    (G.Uamp H G.p)ᴴ * (G.Uamp (H'.only fun Z => Z ⊆ Q) G.p * X * (G.Uamp (H'.only fun Z => Z ⊆ Q) G.p)ᴴ) *
      G.Uamp H G.p = cutRatio G H H' rapid_A * X * cutRatio G H' H rapid_A := by
  rw [← G.ampInv_A_eq, ← G.ampInv_A_eq, G.Uamp_eq, G.Uamp_eq, ← (amp_conj_keep G H' rapid_A h' hX).1,
    cutRatio, cutRatio]
  simp only [Matrix.mul_assoc]

end Cut

/-! ### Boxes of tiles -/

section TileBoxes

/-- **The boxes `Q_j`.** The union of the tiles of level `j` that meet the ball of radius `2000 l_j` about
`x`. -/
def tileBox (x : Site L) (j : ℕ) : Finset (Site L) :=
  {y | ∃ z, Site.dist z x ≤ 2000 * G.side j ∧ G.idx j z = G.idx j y}

variable {G} {x y z : Site L} {i j : ℕ}

theorem mem_box : y ∈ tileBox G x j ↔ ∃ z, Site.dist z x ≤ 2000 * G.side j ∧ G.idx j z = G.idx j y :=
  mem_filter_univ y

theorem mem_box_of_idx_eq (h : y ∈ tileBox G x j) (h' : G.idx j y = G.idx j z) : z ∈ tileBox G x j := by
  obtain ⟨w, h₁, h₂⟩ := mem_box.mp h
  exact mem_box.mpr ⟨w, h₁, h₂.trans h'⟩

theorem mem_box_of_dist (h : Site.dist y x ≤ 2000 * G.side j) : y ∈ tileBox G x j := mem_box.mpr ⟨y, h, rfl⟩

theorem dist_le_of_idx_eq (h : G.idx j y = G.idx j z) : Site.dist y z ≤ 2 * G.side j :=
  tile_diamLE (G.num_pos j) (G.idx j z) y (mem_tile.mpr h) z (mem_tile_self _ z)

theorem dist_le_of_mem_box (h : y ∈ tileBox G x j) : Site.dist y x ≤ 2002 * G.side j := by
  obtain ⟨w, h₁, h₂⟩ := mem_box.mp h
  have h₃ := dist_le_of_idx_eq h₂.symm
  have h₄ := Site.dist_triangle y w x
  omega

theorem lt_dist_of_notMem_box (h : z ∉ tileBox G x j) : 2000 * G.side j < Site.dist z x := by
  by_contra h'
  exact h (mem_box_of_dist (not_lt.mp h'))

theorem box_top (x : Site L) : tileBox G x G.p = univ :=
  eq_univ_of_forall fun y => mem_box.mpr ⟨x, by rw [Site.dist_self]; exact Nat.zero_le _,
    (G.idx_of_top_le le_rfl x).trans (G.idx_of_top_le le_rfl y).symm⟩

omit [NeZero L] in
theorem side_step (hj : j + 1 ≤ G.p) : 10000 * G.side j ≤ G.side (j + 1) :=
  (Nat.mul_le_mul_right _ G.hM).trans (G.mul_side_le hj)

theorem box_subset_succ (hj : j + 1 ≤ G.p) : tileBox G x j ⊆ tileBox G x (j + 1) := fun y hy => by
  have h₁ := dist_le_of_mem_box hy
  have h₂ := side_step hj
  exact mem_box_of_dist (by omega)

theorem box_diamLE (x : Site L) (j : ℕ) : DiamLE (tileBox G x j) (4004 * G.side j) := fun y hy z hz => by
  have h₁ := dist_le_of_mem_box hy
  have h₂ := dist_le_of_mem_box hz
  have h₃ := Site.dist_triangle y x z
  have h₄ := Site.dist_comm x z
  omega

/-- A term of stage at most `j` lies in a box of level `j` or misses it. -/
theorem subset_or_disjoint_box {Z : Finset (Site L)} (h : G.lev Z ≤ j) :
    Z ⊆ tileBox G x j ∨ Disjoint Z (tileBox G x j) := by
  by_cases h₁ : ∃ y ∈ Z, y ∈ tileBox G x j
  · obtain ⟨y, hy, hyb⟩ := h₁
    exact Or.inl fun z hz => mem_box_of_idx_eq hyb (G.lev_le_iff.mp h y hy z hz)
  · push Not at h₁
    exact Or.inr (disjoint_left.mpr h₁)

/-! ### Supports of late products -/

section Supports
variable {q : ℕ} {b : ℝ} {H H' : Interaction L q r₀ b} {ν : ℝ → ℂ} (hν : RapidKernel ν)

/-- **Cones of the late steps** have radius `576 l_i`. -/
theorem supportedOn_late_conj (hi : i ≤ G.p) (H : Interaction L q r₀ b) {W : Finset (Site L)}
    {X : Op (Site L) q} (hX : SupportedOn W X) :
    SupportedOn (thicken W (576 * G.side i)) (lateInv G H hν i i * X * lateProd G H hν i i) := by
  have h := (G.cone_subset_of_zone (i := i) (lo := i + 1) hi (Nat.le_succ i) le_rfl (G.late_sublist i)
    G.late_le (g := G.stepGate H hν i) (fun Z hZ => G.region_subset_zone hi (G.mem_late.mp hZ).2.le) W).1
  refine (supportedOn_conj _ hX).mono (h.trans (thicken_mono Subset.rfl ?_))
  have : i + 4 - (i + 1) = 3 := by omega
  rw [this]
  exact le_of_eq (by ring)

/-- **The support of a late ratio.** If two interactions differ only in terms that are not contained in `Q`,
the ratio of their late products acts near the complement of `Q`. -/
theorem supportedOn_late_ratio (hi : i ≤ G.p) {Q : Finset (Site L)}
    (h : ∀ Z, H'.term Z ≠ H.term Z → ∃ z ∈ Z, z ∉ Q) :
    SupportedOn (thicken Qᶜ (577 * G.side i)) (lateInv G H' hν i i * lateProd G H hν i i) := by
  classical
  let D : Finset (Site L) → Prop := fun Z => ∃ Y, Y ⊆ G.region i Z ∧ H'.term Y ≠ H.term Y
  have h₁ := supportedOn_ratio_right (l := G.late i) (S := G.region i) (D := D) (G := G.stepGate H' hν i)
    (G' := G.stepGate H hν i) (fun _ _ => Subset.rfl) (fun _ _ => Subset.rfl) fun Z hZ hD => by
      refine stepGate_op_congr G hν (fun Y _ hY => ?_) (G.mem_order.mp (G.mem_late.mp hZ).1).2
      by_contra h₂
      exact hD ⟨Y, hY, h₂⟩
  refine h₁.mono ?_
  -- marked steps have regions near the complement of `Q`
  have hD : ∀ Z ∈ G.late i, D Z → G.region i Z ⊆ thicken Qᶜ (G.side i) := fun Z hZ hD y hy => by
    obtain ⟨Y, hY, h₂⟩ := hD
    obtain ⟨z, hz, hzQ⟩ := h Y h₂
    have h₃ := hY hz
    rw [G.region_of_lt (G.mem_late.mp hZ).2, Scales.mem_ball] at hy h₃
    refine mem_thicken.mpr ⟨z, mem_compl.mpr hzQ, ?_⟩
    have h₄ := Site.dist_triangle y (Scales.anchor Z) z
    have h₅ := Site.dist_comm (Scales.anchor Z) z
    have h₆ := G.len_le_side hi
    omega
  have h₂ := RegularAmplitude.suppUnion_reached_subset_cone (S := G.region i) (D := D) (G.late i)
    (Z := ∅) (W := thicken Qᶜ (G.side i)) (empty_subset _) hD
  rw [empty_union] at h₂
  refine h₂.trans ?_
  have h₃ := (G.cone_subset_of_zone (i := i) (lo := i + 1) hi (Nat.le_succ i) le_rfl (G.late_sublist i)
    G.late_le (g := G.stepGate H hν i) (fun Z hZ => G.region_subset_zone hi (G.mem_late.mp hZ).2.le)
    (thicken Qᶜ (G.side i))).1
  rw [cone_map] at h₃
  refine Subset.trans h₃ ((thicken_thicken_subset _ _ _).trans (thicken_mono Subset.rfl ?_))
  have : i + 4 - (i + 1) = 3 := by omega
  rw [this]
  exact le_of_eq (by ring)

/-- The region of an early step lies in a box of level `i` or misses it. -/
theorem region_subset_or_disjoint_box {Z : Finset (Site L)} (h : G.lev Z ≤ i) {W : Finset (Site L)}
    (hW : ∀ y ∈ W, ∀ z, G.idx i y = G.idx i z → z ∈ W) :
    G.region i Z ⊆ W ∨ Disjoint (G.region i Z) W := by
  rw [G.region_of_le h]
  by_cases h₁ : ∃ y ∈ tile L (G.num (G.lev Z)) (G.idx (G.lev Z) (Scales.anchor Z)), y ∈ W
  · obtain ⟨y, hy, hyW⟩ := h₁
    exact Or.inl fun z hz => hW y hyW z
      (G.idx_eq_of_le h ((mem_tile.mp hy).trans (mem_tile.mp hz).symm))
  · push Not at h₁
    exact Or.inr (disjoint_left.mpr h₁)

/-- **The cells and the early steps do not leave a union of tiles.** -/
theorem supportedOn_early_conj (H : Interaction L q r₀ b) {W : Finset (Site L)}
    (hW : ∀ y ∈ W, ∀ z, G.idx i y = G.idx i z → z ∈ W) {X : Op (Site L) q} (hX : SupportedOn W X) :
    SupportedOn W (earlyInv G H rapid_F i * (GibbsDepth.gibbsRoot (-G.cellHam H) * X * G.cellRoot H) *
      earlyProd G H rapid_F i) := by
  refine supportedOn_conj_self (fun g hg => ?_) ?_
  · obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp hg
    exact region_subset_or_disjoint_box (of_decide_eq_true (List.mem_filter.mp hZ).2) hW
  · have h₁ : G.cellHam H = G.cellHam (H.only fun Z => G.lev Z = 0) := by
      refine sum_congr rfl fun Z hZ => (Interaction.only_term_of_pos (A := fun Z => G.lev Z = 0) ?_).symm
      exact G.mem_internal.mp hZ
    have h₂ := (cellRoot_conj_keep G (H.only fun Z => G.lev Z = 0) (Q := W) (fun Z h₀ => ?_) hX).2
    · rw [Scales.cellRoot, ← h₁] at h₂
      exact h₂
    · have h₃ : G.lev Z = 0 := by_contra fun h₃ =>
        h₀ (Interaction.only_term_of_neg (A := fun Z => G.lev Z = 0) h₃)
      by_cases h₄ : ∃ y ∈ Z, y ∈ W
      · obtain ⟨y, hy, hyW⟩ := h₄
        exact Or.inl fun z hz => hW y hyW z
          (G.lev_le_iff.mp (h₃.le.trans (Nat.zero_le i)) y hy z hz)
      · push Not at h₄
        exact Or.inr (disjoint_left.mpr h₄)

end Supports

/-! ### The interactions of the boxes -/

section Boxes
variable {q : ℕ} {b : ℝ} (G) (H : Interaction L q r₀ b) (x : Site L) (j : ℕ)

/-- The terms in the box of level `j`. -/
def boxInt : Interaction L q r₀ b := H.only fun Z => Z ⊆ tileBox G x j

/-- The terms in the box of level `j + 1`, without those that cross the boundary of the box of level `j`. -/
def cutInt : Interaction L q r₀ b :=
  H.only fun Z => Z ⊆ tileBox G x (j + 1) ∧ (Z ⊆ tileBox G x j ∨ Disjoint Z (tileBox G x j))

variable {G H x j}

theorem boxInt_term {Z : Finset (Site L)} (h : Z ⊆ tileBox G x j) : (boxInt G H x j).term Z = H.term Z :=
  Interaction.only_term_of_pos (A := fun Z => Z ⊆ tileBox G x j) h

theorem boxInt_term_of_not {Z : Finset (Site L)} (h : ¬ Z ⊆ tileBox G x j) : (boxInt G H x j).term Z = 0 :=
  Interaction.only_term_of_neg (A := fun Z => Z ⊆ tileBox G x j) h

theorem boxInt_top : boxInt G H x G.p = H := interaction_ext fun Z =>
  boxInt_term (by rw [box_top]; exact subset_univ Z)

theorem cutInt_term {Z : Finset (Site L)} (h : Z ⊆ tileBox G x (j + 1))
    (h' : Z ⊆ tileBox G x j ∨ Disjoint Z (tileBox G x j)) : (cutInt G H x j).term Z = H.term Z :=
  Interaction.only_term_of_pos
    (A := fun Z => Z ⊆ tileBox G x (j + 1) ∧ (Z ⊆ tileBox G x j ∨ Disjoint Z (tileBox G x j))) ⟨h, h'⟩

theorem cutInt_term_of_not {Z : Finset (Site L)}
    (h : ¬ (Z ⊆ tileBox G x (j + 1) ∧ (Z ⊆ tileBox G x j ∨ Disjoint Z (tileBox G x j)))) :
    (cutInt G H x j).term Z = 0 :=
  Interaction.only_term_of_neg
    (A := fun Z => Z ⊆ tileBox G x (j + 1) ∧ (Z ⊆ tileBox G x j ∨ Disjoint Z (tileBox G x j))) h

/-- The cut only removes terms of stages after `j`. -/
theorem cutInt_eq_of_lev {Z : Finset (Site L)} (h : G.lev Z ≤ j) :
    (cutInt G H x j).term Z = (boxInt G H x (j + 1)).term Z := by
  by_cases h₁ : Z ⊆ tileBox G x (j + 1)
  · rw [cutInt_term h₁ (subset_or_disjoint_box h), boxInt_term h₁]
  · rw [cutInt_term_of_not fun h => h₁ h.1, boxInt_term_of_not h₁]

theorem cutInt_separate (Z : Finset (Site L)) (h : (cutInt G H x j).term Z ≠ 0) :
    Z ⊆ tileBox G x j ∨ Disjoint Z (tileBox G x j) := by
  by_contra h'
  exact h (cutInt_term_of_not fun h => h' h.2)

theorem cutInt_only (hj : j + 1 ≤ G.p) :
    ((cutInt G H x j).only fun Z => Z ⊆ tileBox G x j) = boxInt G H x j := interaction_ext fun Z => by
  by_cases h : Z ⊆ tileBox G x j
  · rw [Interaction.only_term_of_pos (A := fun Z => Z ⊆ tileBox G x j) h, boxInt_term h,
      cutInt_term (h.trans (box_subset_succ hj)) (Or.inl h)]
  · rw [Interaction.only_term_of_neg (A := fun Z => Z ⊆ tileBox G x j) h, boxInt_term_of_not h]

/-- The removed terms are not contained in the box of level `j`. -/
theorem cutInt_ne {Z : Finset (Site L)}
    (h : (cutInt G H x j).term Z ≠ (boxInt G H x (j + 1)).term Z) : ∃ z ∈ Z, z ∉ tileBox G x j := by
  by_contra h'
  push Not at h'
  refine h ?_
  by_cases h₁ : Z ⊆ tileBox G x (j + 1)
  · rw [cutInt_term h₁ (Or.inl h'), boxInt_term h₁]
  · rw [cutInt_term_of_not fun h => h₁ h.1, boxInt_term_of_not h₁]

/-- The constant in the bound for the strength of the late terms in a box of the next level. -/
def boxStrength (r₀ M : ℕ) : ℝ := 648 * r₀ * 4004 ^ 2 * M ^ 4

/-- **The late terms in a box** sit at the boundaries of the tiles of level `j`, so their total strength is
`O(b r_j)`. -/
theorem late_strength_le (hj : j + 1 ≤ G.p) {H' : Interaction L q r₀ b}
    (h : ∀ Z, H'.term Z = 0 ∨ Z ⊆ tileBox G x (j + 1) ∧ H'.term Z = H.term Z) :
    ((G.late j).map fun Z => ‖H'.term Z‖).sum ≤ boxStrength r₀ G.M * (b * G.len j) := by
  classical
  have hb := strength_nonneg H
  have hs : G.side j ≤ 4004 * G.side (j + 1) := by have := side_step hj; omega
  have h₁ := G.sum_crossing_le H (j := j) ((Nat.le_succ j).trans hj) (box_diamLE x (j + 1)) hs
  have h₂ : ((G.late j).map fun Z => ‖H'.term Z‖).sum ≤
      ∑ Z ∈ G.crossing with j < G.lev Z ∧ ¬ Disjoint (G.region j Z) (tileBox G x (j + 1)), ‖H.term Z‖ := by
    rw [← List.sum_toFinset _ (G.nodup_late j)]
    calc ∑ Z ∈ (G.late j).toFinset, ‖H'.term Z‖
        = ∑ Z ∈ (G.late j).toFinset with H'.term Z ≠ 0, ‖H.term Z‖ := by
          rw [sum_filter]
          refine sum_congr rfl fun Z _ => ?_
          split_ifs with h₃
          · rw [((h Z).resolve_left h₃).2]
          · rw [not_not.mp h₃, norm_zero]
      _ ≤ _ := by
          refine sum_le_sum_of_subset_of_nonneg (fun Z hZ => ?_) fun _ _ _ => norm_nonneg _
          obtain ⟨h₃, h₄⟩ := mem_filter.mp hZ
          obtain ⟨h₅, h₆⟩ := G.mem_late.mp (List.mem_toFinset.mp h₃)
          have h₇ := G.mem_order.mp h₅
          obtain ⟨y, hy⟩ := G.nonempty_of_lev_pos h₇.1
          exact mem_filter.mpr ⟨G.mem_crossing.mpr h₇, h₆, not_disjoint_iff.mpr
            ⟨y, G.subset_region j h₇.2 hy, ((h Z).resolve_left h₄).1 hy⟩⟩
  refine h₂.trans (h₁.trans ?_)
  have hside : (G.side (j + 1) : ℝ) ≤ G.M ^ 2 * G.len j := by
    have := G.side_succ_le hj
    exact_mod_cast (Nat.le_succ _).trans this
  have hlen : (G.len j : ℝ) ≤ G.side j := by exact_mod_cast G.len_le_side ((Nat.le_succ j).trans hj)
  have hpos : (0 : ℝ) < G.len j := by exact_mod_cast G.len_pos j
  rw [boxStrength]
  push_cast
  calc 648 * (r₀ : ℝ) * b * (4004 * (G.side (j + 1) : ℝ)) ^ 2 / G.side j
      ≤ 648 * (r₀ : ℝ) * b * (4004 * (G.M ^ 2 * G.len j)) ^ 2 / G.len j := by gcongr
    _ = _ := by field_simp

end Boxes

end TileBoxes

/-! ### Similarities by a product of three factors -/

/-- **A similarity that is almost local.** `P = Ai P₀ C`, where `A`, `C` are close to the identity, and `P₀`
does not act on the set `S`. -/
structure Factor {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} (S : Finset V) (ε κ : ℝ)
    (P Pi A Ai C Ci P₀ P₀i : Op V q) : Prop where
  eq : P = Ai * P₀ * C
  eq_inv : Pi = Ci * P₀i * A
  A_inv : A * Ai = 1
  C_inv : Ci * C = 1
  local_eq : ∀ X, SupportedOn S X → P₀i * X * P₀ = X
  A_le : ‖A - 1‖ ≤ ε
  Ai_le : ‖Ai - 1‖ ≤ ε
  C_le : ‖C - 1‖ ≤ ε
  Ci_le : ‖Ci - 1‖ ≤ ε
  P₀_le : ‖P₀‖ ≤ κ
  P₀i_le : ‖P₀i‖ ≤ κ
  one_le : 1 ≤ κ
  nonneg : 0 ≤ ε
  le_one : ε ≤ 1

namespace Factor
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [Nonempty (Word V q)] {S : Finset V} {ε κ : ℝ}
  {P Pi A Ai C Ci P₀ P₀i : Op V q} (F : Factor S ε κ P Pi A Ai C Ci P₀ P₀i)
  {𝒱 : Type*} {N : Size 𝒱 (Word V q)} {X : 𝒱 → Op V q} {a : ℝ}
include F

omit [Nonempty (Word V q)] in
/-- If the middle factor does not act, only the two outer factors are left. -/
theorem conj_eq {Y : Op V q} (hY : SupportedOn S (A * Y * Ai)) :
    Pi * Y * P = Ci * (A * Y * Ai) * C := by
  rw [F.eq, F.eq_inv]
  calc _ = Ci * (P₀i * (A * Y * Ai) * P₀) * C := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [F.local_eq _ hY]

/-- **An operator that stays inside** changes its size only by a factor close to one. -/
theorem conj_inner (h : N.bd X a) (hX : ∀ v, SupportedOn S (A * X v * Ai)) :
    N.bd (fun v => Pi * X v * P) ((1 + ε) ^ 4 * a) := by
  have h₁ := N.conj_le (N.conj_le h (norm_le_of_sub_one F.A_le) (norm_le_of_sub_one F.Ai_le))
    (norm_le_of_sub_one F.Ci_le) (norm_le_of_sub_one F.C_le)
  exact N.congr (N.mono h₁ (le_of_eq (by ring))) fun v => F.conj_eq (hX v)

/-- **The crude bound**, with the cost of the middle factor. -/
theorem conj_crude (h : N.bd X a) : N.bd (fun v => Pi * X v * P) ((1 + ε) ^ 4 * κ ^ 2 * a) := by
  have hκ := zero_le_one.trans F.one_le
  have h₁ := N.conj_le (N.conj_le (N.conj_le h (norm_le_of_sub_one F.A_le) (norm_le_of_sub_one F.Ai_le))
    F.P₀i_le F.P₀_le) (norm_le_of_sub_one F.Ci_le) (norm_le_of_sub_one F.C_le)
  refine N.congr (N.mono h₁ (le_of_eq (by ring))) fun v => ?_
  rw [F.eq, F.eq_inv]
  simp only [Matrix.mul_assoc]

/-- **An operator inside** is changed by little. -/
theorem conj_sub (h : N.bd X a) (hX : ∀ v, SupportedOn S (X v)) :
    N.bd (fun v => Pi * X v * P - X v) (15 * κ ^ 2 * ε * a) := by
  have ha := N.nonneg h
  have hε0 := F.nonneg
  have h1κ := F.one_le
  have hκ := zero_le_one.trans h1κ
  -- the error of the inner similarity, which costs the middle factor
  have h₁ := N.near h F.A_le F.Ai_le F.le_one
  have h₂ := N.conj_le (N.conj_le h₁ F.P₀i_le F.P₀_le) (norm_le_of_sub_one F.Ci_le)
    (norm_le_of_sub_one F.C_le)
  have h₃ := N.near h F.Ci_le F.C_le F.le_one
  refine N.congr (N.mono (N.add h₂ h₃) ?_) fun v => ?_
  · have e₁ : (1 + ε) * (1 + ε) ≤ 4 := by nlinarith [F.le_one]
    have e₂ : 0 ≤ κ * κ * (3 * ε * a) := by positivity
    have e₃ : ε * a ≤ κ ^ 2 * (ε * a) := le_mul_of_one_le_left (by positivity) (one_le_pow₀ h1κ)
    nlinarith [mul_le_mul_of_nonneg_right e₁ e₂]
  · rw [F.eq, F.eq_inv]
    have h₄ := F.local_eq _ (hX v)
    calc Ci * P₀i * A * X v * (Ai * P₀ * C) - X v
        = Ci * (P₀i * (A * X v * Ai) * P₀) * C - X v := by simp only [Matrix.mul_assoc]
      _ = Ci * (P₀i * (A * X v * Ai - X v) * P₀ + X v) * C - X v := by
          rw [Matrix.mul_sub, Matrix.sub_mul, h₄, sub_add_cancel]
      _ = _ := by rw [Matrix.mul_add, Matrix.add_mul]; abel

end Factor

/-! ### The step from one box to the next -/

/-- The generators of the late steps at the levels `p` and `j` are close, because the exact step and the
restricted step contain the same terms near the restored one. -/
theorem gen_sub_le (r₀ : ℕ) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b) (G : Scales L r₀) {j : ℕ},
      C₀ * (1 + b) ≤ Real.log (G.len j) → ∀ {ν : ℝ → ℂ}, RapidKernel ν → ∀ Z ∈ G.late j,
        ∀ w ∈ Set.Icc (0 : ℝ) 1, ‖G.gen H ν G.p Z w - G.gen H ν j Z w‖ ≤
          ‖H.term Z‖ * Real.exp (-(tailRate r₀ / 8) * (G.len j * Real.log (G.len j))) := by
  obtain ⟨C₀, hC₀, h⟩ := stepGen_local r₀
  refine ⟨C₀, hC₀, fun {L q} _ {b} H G {j} hs {ν} hν Z hZ w hw => ?_⟩
  obtain ⟨hZo, hlev⟩ := G.mem_late.mp hZ
  have hne := G.nonempty_of_lev_pos (G.mem_order.mp hZo).1
  have h₁ := h H H (F := G.present Z) (F' := {Y ∈ G.present Z | Y ⊆ G.region j Z}) (G.len j)
    (Scales.anchor_mem hne) (G.notMem_present hZo) (G.notMem_filter_present hZo _) rfl hs
    (fun Y hY => ?_) hν w hw
  · rw [Scales.gen, Scales.gen, ← G.stepGen_exact H ν hZo (G.lev_le_top Z)]
    exact h₁
  · by_cases h₀ : H.term Y = 0
    · rw [h₀, ite_self, ite_self]
    · have h₁ : Y ⊆ G.region j Z := fun x hx => by
        obtain ⟨y, hy, h₂⟩ := hY
        have h₃ := H.range Y h₀ x hx y hy
        have h₄ := Site.dist_triangle x y (Scales.anchor Z)
        have h₅ := G.r₀_le_len j
        rw [G.region_of_lt hlev, Scales.mem_ball]
        omega
      simp only [mem_filter, h₁, and_true]

section Step
variable (H : Interaction L q r₀ b) (x : Site L) (j : ℕ) {ν : ℝ → ℂ} (hν : RapidKernel ν)

/-- The ball of radius `1000 l_j` about `x`. -/
def innerBall (x : Site L) (j : ℕ) : Finset (Site L) := thicken {x} (1000 * G.side j)

/-- The outer factor of the ratio, `T(H')` for the interaction with the cut. -/
def outer (H' : Interaction L q r₀ b) : Op (Site L) q := lateInv G H' hν j j * lateProd G H' hν j G.p

/-- Its inverse. -/
def outerInv (H' : Interaction L q r₀ b) : Op (Site L) q := lateInv G H' hν j G.p * lateProd G H' hν j j

theorem outer_mul_inv (H' : Interaction L q r₀ b) : outer G j hν H' * outerInv G j hν H' = 1 := by
  rw [outer, outerInv]
  calc _ = lateInv G H' hν j j * (lateProd G H' hν j G.p * lateInv G H' hν j G.p) * lateProd G H' hν j j := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [lateProd_mul_inv, Matrix.mul_one, lateInv_mul_prod]

/-- The error of the comparison level `j` in a box. -/
def stepErr (Λ δ : ℝ) : ℝ := Real.exp (Real.exp (4 * (flowConst * Λ)) * (Λ * δ)) - 1

variable {H x j}

/-- **The ratio for the boundary of a box** is almost local: up to factors close to one it acts near the
boundary, and it costs the strength of the late terms, that is, the perimeter. -/
theorem factor_cutRatio (hj : j + 1 ≤ G.p) {δ : ℝ} (hδ : 0 ≤ δ)
    (hgen : ∀ H' : Interaction L q r₀ b, ∀ Z ∈ G.late j, ∀ w ∈ Set.Icc (0 : ℝ) 1,
      ‖G.gen H' ν G.p Z w - G.gen H' ν j Z w‖ ≤ ‖H'.term Z‖ * δ)
    (hε : stepErr (boxStrength r₀ G.M * (b * G.len j)) δ ≤ 1) :
    Factor (innerBall G x j) (stepErr (boxStrength r₀ G.M * (b * G.len j)) δ)
      (Real.exp (2 * (flowConst * (boxStrength r₀ G.M * (b * G.len j)))))
      (cutRatio G (cutInt G H x j) (boxInt G H x (j + 1)) hν)
      (cutRatio G (boxInt G H x (j + 1)) (cutInt G H x j) hν)
      (outer G j hν (cutInt G H x j)) (outerInv G j hν (cutInt G H x j))
      (outer G j hν (boxInt G H x (j + 1))) (outerInv G j hν (boxInt G H x (j + 1)))
      (lateInv G (cutInt G H x j) hν j j * lateProd G (boxInt G H x (j + 1)) hν j j)
      (lateInv G (boxInt G H x (j + 1)) hν j j * lateProd G (cutInt G H x j) hν j j) := by
  have hjp : j ≤ G.p := (Nat.le_succ j).trans hj
  have hb := strength_nonneg H
  set Λ := boxStrength r₀ G.M * (b * G.len j) with hΛ
  have hΛ0 : 0 ≤ Λ := by rw [hΛ, boxStrength]; positivity
  set H₁ := boxInt G H x (j + 1) with hH₁
  set H₂ := cutInt G H x j with hH₂
  have s₁ : ((G.late j).map fun Z => ‖H₁.term Z‖).sum ≤ Λ := late_strength_le (x := x) (H := H) hj fun Z => by
    by_cases h : Z ⊆ tileBox G x (j + 1)
    · exact Or.inr ⟨h, boxInt_term h⟩
    · exact Or.inl (boxInt_term_of_not h)
  have s₂ : ((G.late j).map fun Z => ‖H₂.term Z‖).sum ≤ Λ := late_strength_le (x := x) (H := H) hj fun Z => by
    by_cases h : Z ⊆ tileBox G x (j + 1) ∧ (Z ⊆ tileBox G x j ∨ Disjoint Z (tileBox G x j))
    · exact Or.inr ⟨h.1, cutInt_term h.1 h.2⟩
    · exact Or.inl (cutInt_term_of_not h)
  have a₁ := late_error G H₁ hν j G.p hδ s₁ (hgen H₁)
  have a₂ := late_error G H₂ hν j G.p hδ s₂ (hgen H₂)
  have n₁ := lateNorm_le G H₁ hν j j s₁
  have n₂ := lateNorm_le G H₂ hν j j s₂
  have hagree : ∀ Z, G.lev Z ≤ j → H₂.term Z = H₁.term Z := fun Z hZ => cutInt_eq_of_lev hZ
  have hdisj : Disjoint (thicken (tileBox G x j)ᶜ (577 * G.side j)) (innerBall G x j) := by
    refine disjoint_left.mpr fun y hy hy' => ?_
    obtain ⟨z, hz, h₁⟩ := mem_thicken.mp hy
    have h₂ := lt_dist_of_notMem_box (mem_compl.mp hz)
    rw [innerBall, Scales.mem_ball] at hy'
    have h₃ := Site.dist_triangle z y x
    have h₄ := Site.dist_comm z y
    have h₅ := G.side_pos j
    omega
  have hs₁ := supportedOn_late_ratio (H' := H₂) (H := H₁) hν hjp (Q := tileBox G x j) fun Z h => cutInt_ne h
  have hc : ∀ A B : Op (Site L) q, ‖A‖ ≤ Real.exp (flowConst * Λ) → ‖B‖ ≤ Real.exp (flowConst * Λ) →
      ‖A * B‖ ≤ Real.exp (2 * (flowConst * Λ)) := fun A B hA hB => by
    rw [two_mul, Real.exp_add]
    exact (norm_mul_le _ _).trans (mul_le_mul hA hB (norm_nonneg _) (Real.exp_pos _).le)
  have hinv : lateInv G H₁ hν j j * lateProd G H₂ hν j j *
      (lateInv G H₂ hν j j * lateProd G H₁ hν j j) = 1 := by
    calc _ = lateInv G H₁ hν j j * (lateProd G H₂ hν j j * lateInv G H₂ hν j j) * lateProd G H₁ hν j j := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [lateProd_mul_inv, Matrix.mul_one, lateInv_mul_prod]
  exact {
    eq := by
      rw [cutRatio, ampInv_mul_amp G hν hjp hagree, outer, outerInv]
      calc _ = lateInv G H₂ hν j G.p * 1 * 1 * lateProd G H₁ hν j G.p := by
            rw [Matrix.mul_one, Matrix.mul_one]
        _ = _ := by
            rw [← lateProd_mul_inv G H₂ hν j j]
            nth_rw 2 [lateProd_mul_inv G H₂ hν j j]
            rw [← lateProd_mul_inv G H₁ hν j j]
            simp only [Matrix.mul_assoc]
    eq_inv := by
      rw [cutRatio, ampInv_mul_amp G hν hjp fun Z hZ => (hagree Z hZ).symm, outer, outerInv]
      calc _ = lateInv G H₁ hν j G.p * 1 * 1 * lateProd G H₂ hν j G.p := by
            rw [Matrix.mul_one, Matrix.mul_one]
        _ = _ := by
            rw [← lateProd_mul_inv G H₁ hν j j]
            nth_rw 2 [lateProd_mul_inv G H₁ hν j j]
            rw [← lateProd_mul_inv G H₂ hν j j]
            simp only [Matrix.mul_assoc]
    A_inv := outer_mul_inv G j hν H₂
    C_inv := mul_eq_one_comm.mp (outer_mul_inv G j hν H₁)
    local_eq := fun X hX => by
      rw [Matrix.mul_assoc, ← (hs₁.commute hX hdisj).eq, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
    A_le := a₂.1
    Ai_le := a₂.2
    C_le := a₁.1
    Ci_le := a₁.2
    P₀_le := hc _ _ n₂.2 n₁.1
    P₀i_le := hc _ _ n₁.2 n₂.1
    one_le := Real.one_le_exp (by have := flowConst_nonneg; positivity)
    nonneg := (norm_nonneg _).trans a₁.1
    le_one := hε }

end Step

/-! ### One step for the similarities -/

section OneStep
variable {H : Interaction L q r₀ b} {x : Site L} {j k : ℕ} {Y : Op (Site L) q}

/-- The similarity `R⁻¹ Y R` by the exact amplitude `R` of an interaction. -/
def exactConj (H : Interaction L q r₀ b) (Y : Op (Site L) q) : Op (Site L) q :=
  exactInv G H * Y * exactAmp G H

variable {G}

/-- **Eq. (50) for two boxes.** -/
theorem exactConj_succ (hj : j + 1 ≤ G.p) (hY : SupportedOn (tileBox G x j) Y) :
    exactConj G (boxInt G H x (j + 1)) Y =
      cutRatio G (boxInt G H x (j + 1)) (cutInt G H x j) rapid_F * exactConj G (boxInt G H x j) Y *
        cutRatio G (cutInt G H x j) (boxInt G H x (j + 1)) rapid_F := by
  have h := exact_conj_cut G (H := boxInt G H x (j + 1)) (H' := cutInt G H x j) (i := j)
    (fun Z hZ => cutInt_eq_of_lev hZ) cutInt_separate hY
  rw [cutInt_only hj] at h
  exact h

/-- The same for the unitary factors. -/
theorem conjU_succ (hj : j + 1 ≤ G.p) (hY : SupportedOn (tileBox G x j) Y) :
    (G.Uamp (boxInt G H x (j + 1)) G.p)ᴴ *
        (G.Uamp (boxInt G H x j) G.p * Y * (G.Uamp (boxInt G H x j) G.p)ᴴ) *
        G.Uamp (boxInt G H x (j + 1)) G.p =
      cutRatio G (boxInt G H x (j + 1)) (cutInt G H x j) rapid_A * Y *
        cutRatio G (cutInt G H x j) (boxInt G H x (j + 1)) rapid_A := by
  have h := unitary_conj_cut G (H := boxInt G H x (j + 1)) (H' := cutInt G H x j) cutInt_separate hY
  rw [cutInt_only hj] at h
  exact h

theorem box_mono (hjk : j ≤ k) (hk : k ≤ G.p) : tileBox G x j ⊆ tileBox G x k := by
  induction k, hjk using Nat.le_induction with
  | base => exact Subset.rfl
  | succ k hk' ih => exact (ih ((Nat.le_succ k).trans hk)).trans (box_subset_succ hk)

/-- **An operator on a smaller box stays inside** after the similarity by the amplitude of a larger box. -/
theorem supportedOn_outer_conj (hj : j + 1 ≤ G.p) (hk : k + 1 ≤ j) (hY : SupportedOn (tileBox G x k) Y) :
    SupportedOn (innerBall G x j) (outer G j rapid_F (cutInt G H x j) * exactConj G (boxInt G H x j) Y *
      outerInv G j rapid_F (cutInt G H x j)) := by
  have hjp : j ≤ G.p := (Nat.le_succ j).trans hj
  have hYj := hY.mono (box_mono (G := G) (x := x) ((Nat.le_succ k).trans hk) hjp)
  have e₁ : exactConj G (boxInt G H x j) Y = exactConj G (cutInt G H x j) Y := by
    rw [exactConj, exactConj, exact_conj_keep G (cutInt G H x j) cutInt_separate hYj, cutInt_only hj]
  -- the union of tiles of level `j` that meet the small box
  set W : Finset (Site L) := {y | ∃ z ∈ tileBox G x k, G.idx j z = G.idx j y} with hW
  have hWs : ∀ y ∈ W, ∀ z, G.idx j y = G.idx j z → z ∈ W := fun y hy z hz => by
    obtain ⟨w, h₁, h₂⟩ := (mem_filter_univ y).mp hy
    exact (mem_filter_univ z).mpr ⟨w, h₁, h₂.trans hz⟩
  have hYW : SupportedOn W Y := hY.mono fun y hy => (mem_filter_univ y).mpr ⟨y, hy, rfl⟩
  set H₂ := cutInt G H x j with hH₂
  have h₁ := supportedOn_late_conj rapid_F hjp H₂ (supportedOn_early_conj (i := j) H₂ hWs hYW)
  have e₂ : outer G j rapid_F H₂ * exactConj G H₂ Y * outerInv G j rapid_F H₂ =
      lateInv G H₂ rapid_F j j * (earlyInv G H₂ rapid_F j *
        (GibbsDepth.gibbsRoot (-G.cellHam H₂) * Y * G.cellRoot H₂) * earlyProd G H₂ rapid_F j) *
          lateProd G H₂ rapid_F j j := by
    rw [exactConj, exactAmp, exactInv, outer, outerInv, G.Vinv_eq, G.Vamp_eq, ampInv_eq G H₂ rapid_F hjp,
      amp_eq G H₂ rapid_F hjp]
    calc _ = lateInv G H₂ rapid_F j j * (lateProd G H₂ rapid_F j G.p * lateInv G H₂ rapid_F j G.p) *
          (earlyInv G H₂ rapid_F j * (GibbsDepth.gibbsRoot (-G.cellHam H₂) * Y * G.cellRoot H₂) *
            earlyProd G H₂ rapid_F j) * (lateProd G H₂ rapid_F j G.p * lateInv G H₂ rapid_F j G.p) *
              lateProd G H₂ rapid_F j j := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [lateProd_mul_inv, Matrix.mul_one, Matrix.mul_one]
  rw [e₁, e₂]
  refine h₁.mono fun y hy => ?_
  obtain ⟨w, hw, h₂⟩ := mem_thicken.mp hy
  obtain ⟨z, hz, h₃⟩ := (mem_filter_univ w).mp hw
  have h₄ := dist_le_of_idx_eq h₃.symm
  have h₅ := dist_le_of_mem_box hz
  have h₆ := side_step ((Nat.succ_le_succ (Nat.le_of_succ_le_succ (hk.trans (Nat.le_succ j)))).trans hj)
  have h₇ : 10000 * G.side k ≤ G.side j := (side_step (hk.trans hjp)).trans (G.side_mono hk)
  have h₈ := Site.dist_triangle y w x
  have h₉ := Site.dist_triangle w z x
  rw [innerBall, Scales.mem_ball]
  omega

end OneStep

/-! ### The parts of a filter -/

section Parts
variable (H : Interaction L q r₀ b) (x : Site L) {𝒱 : Type*} (B : ℕ → 𝒱 → Op (Site L) q)

/-- `Y_j = U_j B_j U_j†` for the filter `B_j` of the terms in the box of level `j`. -/
def lifted (j : ℕ) (v : 𝒱) : Op (Site L) q :=
  G.Uamp (boxInt G H x j) G.p * B j v * (G.Uamp (boxInt G H x j) G.p)ᴴ

/-- **The parts `D_j`** of a filter: `D_0 = U† Y_0 U` and `D_{j+1} = U† (Y_{j+1} - Y_j) U`. -/
def filterPart : ℕ → 𝒱 → Op (Site L) q
  | 0, v => (G.Uamp H G.p)ᴴ * lifted G H x B 0 v * G.Uamp H G.p
  | j + 1, v => (G.Uamp H G.p)ᴴ * (lifted G H x B (j + 1) v - lifted G H x B j v) * G.Uamp H G.p

theorem Uamp_star_mul (H : Interaction L q r₀ b) (j : ℕ) : (G.Uamp H j)ᴴ * G.Uamp H j = 1 :=
  (G.Uamp_mem_unitary H j).1

theorem Uamp_mul_star (H : Interaction L q r₀ b) (j : ℕ) : G.Uamp H j * (G.Uamp H j)ᴴ = 1 :=
  (G.Uamp_mem_unitary H j).2

/-- The parts sum to the filter of the whole Hamiltonian. -/
theorem sum_part (v : 𝒱) : ∑ j ∈ range (G.p + 1), filterPart G H x B j v = B G.p v := by
  have h : ∀ n, ∑ j ∈ range (n + 1), filterPart G H x B j v =
      (G.Uamp H G.p)ᴴ * lifted G H x B n v * G.Uamp H G.p := fun n => by
    induction n with
    | zero => rw [zero_add, sum_range_one]; rfl
    | succ n ih => rw [sum_range_succ, ih, filterPart, Matrix.mul_sub, Matrix.sub_mul]; abel
  rw [h, lifted, boxInt_top]
  calc _ = ((G.Uamp H G.p)ᴴ * G.Uamp H G.p) * B G.p v * ((G.Uamp H G.p)ᴴ * G.Uamp H G.p) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [Uamp_star_mul, Matrix.one_mul, Matrix.mul_one]

variable {G H x B}

theorem supportedOn_lifted {j : ℕ} {v : 𝒱} (hB : SupportedOn (tileBox G x j) (B j v)) :
    SupportedOn (tileBox G x j) (lifted G H x B j v) := by
  have h : SupportedOn (tileBox G x j) (G.Uamp (boxInt G H x j) G.p) := by
    rw [G.Uamp_eq]; exact (supportedOn_amp_keep G H rapid_A).1
  exact (h.mul hB).mul h.conjTranspose

theorem rotate_part (Y : Op (Site L) q) :
    G.Uamp H G.p * ((G.Uamp H G.p)ᴴ * Y * G.Uamp H G.p) * (G.Uamp H G.p)ᴴ = Y := by
  calc _ = (G.Uamp H G.p * (G.Uamp H G.p)ᴴ) * Y * (G.Uamp H G.p * (G.Uamp H G.p)ᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [Uamp_mul_star, Matrix.one_mul, Matrix.mul_one]

/-- **The rotated parts are local.** -/
theorem supportedOn_rotated_part {j : ℕ} (hj : j ≤ G.p)
    (hB : ∀ i ≤ G.p, ∀ v, SupportedOn (tileBox G x i) (B i v)) (v : 𝒱) :
    SupportedOn (tileBox G x j) (G.Uamp H G.p * filterPart G H x B j v * (G.Uamp H G.p)ᴴ) := by
  cases j with
  | zero => rw [filterPart, rotate_part]; exact supportedOn_lifted (hB 0 hj v)
  | succ j =>
    rw [filterPart, rotate_part]
    exact (supportedOn_lifted (hB _ hj v)).sub
      ((supportedOn_lifted (hB j ((Nat.le_succ j).trans hj) v)).mono (box_subset_succ hj))

/-- The similarity by `e^{-K/2}`. -/
def rootConj (H : Interaction L q r₀ b) (X : Op (Site L) q) : Op (Site L) q :=
  GibbsDepth.gibbsRoot (-H.energy) * X * GibbsDepth.gibbsRoot H.energy

theorem exactConj_rotated (X : Op (Site L) q) :
    exactConj G H (G.Uamp H G.p * X * (G.Uamp H G.p)ᴴ) = rootConj H X := exactInv_conj G H X

theorem rootConj_part (Y : Op (Site L) q) :
    rootConj H ((G.Uamp H G.p)ᴴ * Y * G.Uamp H G.p) = exactConj G H Y := by
  rw [← exactConj_rotated (G := G), rotate_part]

theorem exactConj_lifted (j : ℕ) (v : 𝒱) :
    exactConj G (boxInt G H x j) (lifted G H x B j v) = rootConj (boxInt G H x j) (B j v) :=
  exactConj_rotated _

theorem exactConj_sub (H : Interaction L q r₀ b) (X Y : Op (Site L) q) :
    exactConj G H (X - Y) = exactConj G H X - exactConj G H Y := by
  rw [exactConj, Matrix.mul_sub, Matrix.sub_mul]; rfl

end Parts

/-! ### The bounds for the parts -/

section Bounds
variable [NeZero q] {H : Interaction L q r₀ b} {x : Site L} {ε κ : ℕ → ℝ}

/-- The ratios for the boundaries of all boxes are almost local, for both kernels. -/
structure AllFactors (G : Scales L r₀) (H : Interaction L q r₀ b) (x : Site L) (ε κ : ℕ → ℝ) : Prop where
  factor : ∀ {ν : ℝ → ℂ} (hν : RapidKernel ν), ∀ j, j + 1 ≤ G.p → Factor (innerBall G x j) (ε j) (κ j)
      (cutRatio G (cutInt G H x j) (boxInt G H x (j + 1)) hν)
      (cutRatio G (boxInt G H x (j + 1)) (cutInt G H x j) hν)
      (outer G j hν (cutInt G H x j)) (outerInv G j hν (cutInt G H x j))
      (outer G j hν (boxInt G H x (j + 1))) (outerInv G j hν (boxInt G H x (j + 1)))
      (lateInv G (cutInt G H x j) hν j j * lateProd G (boxInt G H x (j + 1)) hν j j)
      (lateInv G (boxInt G H x (j + 1)) hν j j * lateProd G (cutInt G H x j) hν j j)
  prod_le : ∀ m n, ∏ i ∈ Ico m n, (1 + ε i) ^ 4 ≤ 2
  one_le : ∀ i, 1 ≤ κ i
  nonneg : ∀ i, 0 ≤ ε i

variable {G} (hF : AllFactors G H x ε κ) {𝒱 : Type*}

include hF in
/-- **No further cost.** For a family on the box of level `k` the similarity by the amplitude of the box of
level `k + 1` and the one by the amplitude of the whole torus have comparable sizes. -/
theorem chain_le {N : Size 𝒱 (Word (Site L) q)} {Y : 𝒱 → Op (Site L) q} {k : ℕ} {a : ℝ}
    (hY : ∀ v, SupportedOn (tileBox G x k) (Y v)) (hk : k + 1 ≤ G.p)
    (h : N.bd (fun v => exactConj G (boxInt G H x (k + 1)) (Y v)) a) :
    N.bd (fun v => exactConj G H (Y v)) (2 * a) := by
  have ha := N.nonneg h
  have key : ∀ n, k + 1 ≤ n → n ≤ G.p →
      N.bd (fun v => exactConj G (boxInt G H x n) (Y v)) ((∏ i ∈ Ico (k + 1) n, (1 + ε i) ^ 4) * a) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => intro _; rw [Ico_self, prod_empty, one_mul]; exact h
    | succ n hn ih =>
      intro hnp
      have hnp' := (Nat.le_succ n).trans hnp
      have F := hF.factor rapid_F n hnp
      have h₁ := F.conj_inner (ih hnp') fun v => supportedOn_outer_conj hnp hn (hY v)
      refine N.congr (N.mono h₁ (le_of_eq ?_)) fun v =>
        exactConj_succ hnp ((hY v).mono (box_mono ((Nat.le_succ k).trans hn) hnp'))
      rw [prod_Ico_succ_top hn]; ring
  have h₁ := key G.p hk le_rfl
  rw [boxInt_top] at h₁
  exact N.mono h₁ (mul_le_mul_of_nonneg_right (hF.prod_le _ _) ha)

/-- **Filters of two boxes and an inner filter.** The family `C j` belongs to the box of level `j`, and `I j`
is a family in the inner ball that is close to `C j` and to `C (j + 1)`. -/
structure Close (N : Size 𝒱 (Word (Site L) q)) (G : Scales L r₀) (x : Site L) (C I : ℕ → 𝒱 → Op (Site L) q)
    (e : ℕ → ℝ) (a : ℝ) : Prop where
  supp : ∀ j, j + 1 ≤ G.p → ∀ v, SupportedOn (innerBall G x j) (I j v)
  low : ∀ j, j + 1 ≤ G.p → N.bd (fun v => C j v - I j v) (e j)
  high : ∀ j, j + 1 ≤ G.p → N.bd (fun v => C (j + 1) v - I j v) (e j)
  size : ∀ j, j + 1 ≤ G.p → N.bd (I j) a
  base : N.bd (C 0) a
  nonneg : ∀ j, 0 ≤ e j

/-- The bound for the change of a filter from the box of level `j` to the next one. -/
def jumpErr (κ ε e : ℕ → ℝ) (a : ℝ) (j : ℕ) : ℝ := 17 * κ j ^ 2 * (e j + a * ε j)

variable {N : Size 𝒱 (Word (Site L) q)} {C I : ℕ → 𝒱 → Op (Site L) q} {e : ℕ → ℝ} {a : ℝ}

include hF in
/-- The filter of the box of level `j`, after the similarity by the ratio, is still close to the inner
filter. -/
theorem pull_near (h : Close N G x C I e a) {ν : ℝ → ℂ} (hν : RapidKernel ν) {j : ℕ} (hj : j + 1 ≤ G.p) :
    N.bd (fun v => cutRatio G (boxInt G H x (j + 1)) (cutInt G H x j) hν * C j v *
        cutRatio G (cutInt G H x j) (boxInt G H x (j + 1)) hν - I j v)
      (16 * κ j ^ 2 * e j + 15 * κ j ^ 2 * ε j * a) := by
  have F := hF.factor hν j hj
  have h₁ := F.conj_crude (h.low j hj)
  have h₂ := F.conj_sub (h.size j hj) (h.supp j hj)
  have he := N.nonneg (h.low j hj)
  have hκ := hF.one_le j
  refine N.congr (N.mono (N.add h₁ h₂) (add_le_add ?_ le_rfl)) fun v => ?_
  · have h₃ : (1 + ε j) ^ 4 ≤ 16 := by
      calc (1 + ε j) ^ 4 ≤ (1 + 1) ^ 4 :=
            pow_le_pow_left₀ (by linarith [F.nonneg]) (by linarith [F.le_one]) 4
        _ = 16 := by norm_num
    gcongr
  · rw [Matrix.mul_sub, Matrix.sub_mul]; abel

include hF in
/-- The filter of the next box is close to the filter of the box of level `j` after the similarity. -/
theorem jump_near (h : Close N G x C I e a) {ν : ℝ → ℂ} (hν : RapidKernel ν) {j : ℕ} (hj : j + 1 ≤ G.p) :
    N.bd (fun v => C (j + 1) v - cutRatio G (boxInt G H x (j + 1)) (cutInt G H x j) hν * C j v *
        cutRatio G (cutInt G H x j) (boxInt G H x (j + 1)) hν) (jumpErr κ ε e a j) := by
  have F := hF.factor hν j hj
  have h₁ := N.sub (h.high j hj) (pull_near hF h hν hj)
  have he := N.nonneg (h.low j hj)
  have ha := N.nonneg (h.size j hj)
  have h₂ : 1 ≤ κ j ^ 2 := one_le_pow₀ (hF.one_le j)
  refine N.congr (N.mono h₁ ?_) fun v => ?_
  · rw [jumpErr]
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (κ j)) ha) F.nonneg, mul_le_mul_of_nonneg_right h₂ he]
  · abel

variable {B : ℕ → 𝒱 → Op (Site L) q}

omit [NeZero q] in
theorem rotate_sub {U X Y : Op (Site L) q} (hU : U * Uᴴ = 1) :
    U * (X - Uᴴ * Y * U) * Uᴴ = U * X * Uᴴ - Y := by
  rw [Matrix.mul_sub, Matrix.sub_mul]
  congr 1
  calc _ = (U * Uᴴ) * Y * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU, Matrix.one_mul, Matrix.mul_one]

include hF in
/-- **The first norm of the parts.** -/
theorem part_first (h : Close N G x B I e a) (hB : ∀ i ≤ G.p, ∀ v, SupportedOn (tileBox G x i) (B i v)) :
    N.bd (filterPart G H x B 0) a ∧
      ∀ j, j + 1 ≤ G.p → N.bd (filterPart G H x B (j + 1)) (jumpErr κ ε e a j) := by
  have hUs : (G.Uamp H G.p)ᴴ ∈ unitary (Op (Site L) q) := Unitary.star_mem (G.Uamp_mem_unitary H G.p)
  constructor
  · refine N.congr (N.conj_unitary hUs (N.conj_unitary (G.Uamp_mem_unitary (boxInt G H x 0) G.p) h.base))
      fun v => ?_
    rw [filterPart, lifted, conjTranspose_conjTranspose]
  · intro j hj
    have h₁ := jump_near hF h rapid_A hj
    refine N.congr (N.conj_unitary hUs (N.conj_unitary (G.Uamp_mem_unitary (boxInt G H x (j + 1)) G.p) h₁))
      fun v => ?_
    rw [filterPart, conjTranspose_conjTranspose, lifted, lifted,
      ← conjU_succ (H := H) (x := x) hj (hB j ((Nat.le_succ j).trans hj) v),
      rotate_sub (Uamp_mul_star (G := G) (boxInt G H x (j + 1)) G.p)]

include hF in
/-- **The second norm of the parts**, after the similarity by `e^{-K/2}`. The exact identity (50) reduces it
to the boxes of the levels `j`, `j + 1` and `j + 2`. -/
theorem part_second (h : Close N G x (fun j v => rootConj (boxInt G H x j) (B j v)) I e a)
    (hB : ∀ i ≤ G.p, ∀ v, SupportedOn (tileBox G x i) (B i v)) :
    N.bd (fun v => rootConj H (filterPart G H x B 0 v)) (2 * (a + jumpErr κ ε e a 0)) ∧
      ∀ j, j + 1 ≤ G.p →
        N.bd (fun v => rootConj H (filterPart G H x B (j + 1) v))
          (32 * κ (j + 1) ^ 2 * jumpErr κ ε e a j) := by
  have ha := N.nonneg h.base
  constructor
  · rcases Nat.eq_zero_or_pos G.p with hp | hp
    · have h₁ := h.base
      have h₂ : boxInt G H x 0 = H := by rw [← hp]; exact boxInt_top
      refine N.congr (N.mono h₁ ?_) fun v => ?_
      · have : 0 ≤ jumpErr κ ε e a 0 := by
          have h₃ := h.nonneg 0
          have h₄ := hF.nonneg 0
          rw [jumpErr]; positivity
        linarith
      · rw [filterPart, rootConj_part (G := G), ← exactConj_lifted (G := G), h₂]
    · have h₁ := pull_near hF h rapid_F (j := 0) hp
      have h₂ := N.add h₁ (h.size 0 hp)
      have h₃ := chain_le hF (N := N) (Y := lifted G H x B 0) (k := 0) (fun v => supportedOn_lifted
        (hB 0 (Nat.zero_le _) v)) hp (a := a + jumpErr κ ε e a 0) ?_
      · exact N.congr h₃ fun v => by rw [filterPart, rootConj_part (G := G)]
      · refine N.congr (N.mono h₂ ?_) fun v => ?_
        · have he := N.nonneg (h.low 0 hp)
          have F := hF.factor rapid_F 0 hp
          rw [jumpErr]
          nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (κ 0)) ha) F.nonneg, mul_nonneg (sq_nonneg (κ 0)) he]
        · rw [exactConj_succ hp (supportedOn_lifted (hB 0 (Nat.zero_le _) v)), exactConj_lifted]
          abel
  · intro j hj
    have hj' := (Nat.le_succ j).trans hj
    have h₁ := jump_near hF h rapid_F hj
    have hpos := N.nonneg h₁
    set Y : 𝒱 → Op (Site L) q := fun v => lifted G H x B (j + 1) v - lifted G H x B j v with hY
    have hYs : ∀ v, SupportedOn (tileBox G x (j + 1)) (Y v) := fun v =>
      (supportedOn_lifted (hB _ hj v)).sub ((supportedOn_lifted (hB j hj' v)).mono (box_subset_succ hj))
    have h₂ : N.bd (fun v => exactConj G (boxInt G H x (j + 1)) (Y v)) (jumpErr κ ε e a j) :=
      N.congr h₁ fun v => by
        rw [hY, exactConj_sub, exactConj_succ hj (supportedOn_lifted (hB j hj' v)), exactConj_lifted,
          exactConj_lifted]
    have hκ : 1 ≤ κ (j + 1) ^ 2 := one_le_pow₀ (hF.one_le (j + 1))
    have key : N.bd (fun v => exactConj G H (Y v)) (32 * κ (j + 1) ^ 2 * jumpErr κ ε e a j) := by
      rcases hj.eq_or_lt with hp | hp
      · rw [hp, boxInt_top] at h₂
        exact N.mono h₂ (by nlinarith [mul_le_mul_of_nonneg_right hκ hpos])
      · have F := hF.factor rapid_F (j + 1) hp
        have h₃ := N.congr (F.conj_crude h₂) fun v => exactConj_succ hp (hYs v)
        refine N.mono (chain_le hF hYs hp h₃) ?_
        have h₄ : (1 + ε (j + 1)) ^ 4 ≤ 16 := by
          calc (1 + ε (j + 1)) ^ 4 ≤ (1 + 1) ^ 4 :=
                pow_le_pow_left₀ (by linarith [F.nonneg]) (by linarith [F.le_one]) 4
            _ = 16 := by norm_num
        have h₅ : 0 ≤ κ (j + 1) ^ 2 * jumpErr κ ε e a j := by positivity
        nlinarith [mul_le_mul_of_nonneg_right h₄ h₅]
    exact N.congr key fun v => by rw [filterPart, rootConj_part (G := G)]

end Bounds

end LocalExpectations.LocalFilter
