/-! ### The correction with the steps that it meets -/

namespace Scales

variable {L r₀ : ℕ} (G : Scales L r₀) [NeZero L] {q : ℕ} {b : ℝ} (H : Interaction L q r₀ b) {ν : ℝ → ℂ}
  (hν : RapidKernel ν) (prm : GateParams)

/-- The correction may be computed with the steps after `Z` whose regions lie in its support. -/
theorem corr_op_gateSteps (j : ℕ) (Z : Finset (Site L)) :
    (G.corr H hν j Z).op = ginv ((G.gateSteps H hν j Z).map (G.stepGate H hν j)) *
      ((G.stepGate H hν j Z).inv * (G.stepGate H hν (j + 1) Z).op) *
        gprod ((G.gateSteps H hν j Z).map (G.stepGate H hν j)) := by
  set l := (Restoration.after (G.late j) Z).map (G.stepGate H hν j) with hl
  set g := (G.stepGate H hν j Z).symm.mul (G.stepGate H hν (j + 1) Z) with hg
  set l' := (G.gateSteps H hν j Z).map (G.stepGate H hν j) with hl'
  have h1 : (G.corr H hν j Z).op = ginv l * g.op * gprod l := rfl
  have h2 : (G.corr H hν j Z).supp = cone l g.supp := rfl
  have e : l' = l.filter fun g' => decide (g'.supp ⊆ (G.corr H hν j Z).supp) := by
    rw [hl', hl, gateSteps, List.filter_map]
    rfl
  have h3 : l'.Sublist l := by rw [e]; exact List.filter_sublist
  have h4 : (hit l g.supp).Sublist l' := by
    have h5 : (hit l g.supp).filter (fun g' => decide (g'.supp ⊆ (G.corr H hν j Z).supp)) =
        hit l g.supp := by
      rw [List.filter_eq_self]
      intro g' hg'
      rw [h2]
      exact decide_eq_true (supp_subset_cone hg')
    rw [e, ← h5]
    exact (hit_sublist l g.supp).filter _
  have h5 : hit l' g.supp = hit l g.supp := by
    have h6 := hit_sublist_hit h3 (Subset.refl g.supp)
    have h7 := hit_sublist_hit h4 (Subset.refl g.supp)
    rw [hit_hit] at h7
    exact h6.eq_of_length_le h7.length_le
  rw [h1, conj_eq_hit l g.supp_op, ← h5, ← conj_eq_hit l' g.supp_op]
  rfl

/-! ### The families and the propagators of the bin steps -/

/-- The family of the terms of a step: for `Z` the new or the old family, for the other steps their own terms. -/
def stepFam (j : ℕ) (Z : Finset (Site L)) (new : Bool) (Y : Finset (Site L)) :
    Finset (Site L) → Op (Site L) q :=
  if Y = Z then (if new then G.newFamily H j Z else G.oldFamily H j Z) else G.stepFamily H j Y

theorem terms_stepFam (j : ℕ) (Z : Finset (Site L)) (new : Bool) (Y : Finset (Site L)) :
    (torusLabels L r₀).Terms (G.stepFam H j Z new Y) b := by
  rw [stepFam]
  split_ifs
  · exact G.terms_newFamily H j Z
  · exact G.terms_oldFamily H j Z
  · exact G.terms_stepFamily H j Y

omit G in
/-- A term lies on the support of its label. -/
theorem supportedOn_supp (Y : Finset (Site L)) : SupportedOn ((torusLabels L r₀).supp Y) (H.term Y) := by
  by_cases hY : DiamLE Y r₀
  · rw [torusLabels.supp_eq hY]; exact H.support Y
  · have h : H.term Y = 0 := by
      by_contra h; exact hY (H.range Y h)
    rw [h]; exact supportedOn_zero _

theorem terms_binFam (B j : ℕ) (Z : Finset (Site L)) (new : Bool) (t : Finset (Site L) × ℕ) :
    (torusLabels L r₀).Terms (G.binFam H B j Z new t) (b + |(t.2 : ℝ) / B| * ‖H.term t.1‖) :=
  (G.terms_stepFam H j Z new t.1).binFamily (H.hermitian t.1) (supportedOn_supp H t.1) _

theorem binFam_strength_nonneg (B : ℕ) (t : Finset (Site L) × ℕ) :
    0 ≤ b + |(t.2 : ℝ) / B| * ‖H.term t.1‖ :=
  add_nonneg (Restoration.strength_nonneg H) (mul_nonneg (abs_nonneg _) (norm_nonneg _))

theorem sum_binFam (B j : ℕ) (Z : Finset (Site L)) (new : Bool) (t : Finset (Site L) × ℕ) :
    ∑ i, G.binFam H B j Z new t i = ∑ i, G.stepFam H j Z new t.1 i + (((t.2 : ℝ) / B : ℝ) : ℂ) • H.term t.1 :=
  TermLabels.sum_binFamily _ _ _ _

/-- The propagator of a bin step. -/
def binProp (B j : ℕ) (Z : Finset (Site L)) (new : Bool) (t : Finset (Site L) × ℕ) : Op (Site L) q :=
  prop (fun r => stepGen ν (∑ i, G.binFam H B j Z new t i) (H.term t.1) r) (1 / B)

/-- The inverse of the propagator of an old bin step. -/
def binPropInv (B j : ℕ) (Z : Finset (Site L)) (t : Finset (Site L) × ℕ) : Op (Site L) q :=
  propInv (fun r => stepGen ν (∑ i, G.binFam H B j Z false t i) (H.term t.1) r) (1 / B)

include hν in
theorem prop_stepGen_bins (j : ℕ) (Z : Finset (Site L)) (new : Bool) (Y : Finset (Site L)) {B : ℕ} (hB : 0 < B) :
    prop (stepGen ν (∑ i, G.stepFam H j Z new Y i) (H.term Y)) 1 =
      ((List.range B).map fun β => G.binProp H (ν := ν) B j Z new (Y, β)).prod := by
  rw [prop_one_eq_bins (continuous_stepGen hν (G.terms_stepFam H j Z new Y).isHermitian_sum (H.hermitian Y)) hB]
  refine congrArg List.prod (List.map_congr_left fun β _ => ?_)
  rw [binProp]
  congr 1
  funext r
  rw [TermLabels.stepGen_shift, sum_binFam]

include hν in
theorem propInv_stepGen_bins (j : ℕ) (Z : Finset (Site L)) (Y : Finset (Site L)) {B : ℕ} (hB : 0 < B) :
    propInv (stepGen ν (∑ i, G.stepFam H j Z false Y i) (H.term Y)) 1 =
      ((List.range B).reverse.map fun β => G.binPropInv H (ν := ν) B j Z (Y, β)).prod := by
  rw [propInv_one_eq_bins (continuous_stepGen hν (G.terms_stepFam H j Z false Y).isHermitian_sum
    (H.hermitian Y)) hB]
  refine congrArg List.prod (List.map_congr_left fun β _ => ?_)
  rw [binPropInv]
  congr 1
  funext r
  rw [TermLabels.stepGen_shift, sum_binFam]

theorem notMem_after {ι : Type*} [DecidableEq ι] {l : List ι} (hl : l.Nodup) (Z : ι) :
    Z ∉ Restoration.after l Z := by
  induction l with
  | nil => simp [Restoration.after]
  | cons Y l ih =>
    rw [List.nodup_cons] at hl
    by_cases h : Y = Z
    · subst h
      rw [Restoration.after_cons_self]
      exact hl.1
    · rw [Restoration.after_cons_of_ne l h]
      exact ih hl.2

/-- `Z` is not a step after `Z`. -/
theorem ne_of_mem_gateSteps {j : ℕ} {Z Y : Finset (Site L)} (hY : Y ∈ G.gateSteps H hν j Z) : Y ≠ Z :=
  fun h => notMem_after (G.nodup_late j) Z (h ▸ (List.mem_filter.mp hY).1)

end Scales
