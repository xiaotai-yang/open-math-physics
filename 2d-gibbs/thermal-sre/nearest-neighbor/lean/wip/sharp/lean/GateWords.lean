import GibbsDepth.LegWords
import GibbsDepth.ThermalList

/-!
# The thermal corrections as sums over words (P1e), first part

`corr j Z` of `ThermalList.lean` is `N⁻¹ V_old⁻¹ V_new N` with the old steps `N` after `Z`. Its change is
`N⁻¹ V_old⁻¹ (V_new - V_old) N` (`Scales.corr_op_sub_one`). The old step of `Z` may be computed with the terms that both
regions contain (`commonTerms`), the new one with all terms of the new region; these two families of terms agree near `Z`
(`Scales.oldFamily_eq_newFamily`), so by the locality of the legs only long legs see the difference.

* `prod_range_sub_prod_range`: the telescoping of a difference of ordered products.
* `Scales.stepFamily`, `Scales.oldFamily`, `Scales.newFamily`: the families of terms of the steps, on the labels
  `torusLabels L r₀`; `Scales.gen_eq_stepFamily`, `Scales.gen_eq_oldFamily`, `Scales.gen_succ_eq_newFamily`.
* `TermLabels.legBound_subset_thicken`: on the torus, the bound of a leg with `k` full steps and `n` residual events lies in
  the ball of radius `F r₀ (k + 1) + (2 F + 1) r₀ n` about the slope (`F` stages of the product formula).
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth

/-! ### Telescoping -/

/-- **Telescoping** of a difference of two ordered products: the factors before the place `k` are those of `g`, the
factors after it those of `f`. -/
theorem prod_range_sub_prod_range {R : Type*} [Ring R] (f g : ℕ → R) (n : ℕ) :
    ((List.range n).map f).prod - ((List.range n).map g).prod =
      ∑ k ∈ range n, ((List.range k).map g).prod * (f k - g k) * (((List.range n).drop (k + 1)).map f).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : ∀ k ∈ range n, (((List.range (n + 1)).drop (k + 1)).map f).prod =
        (((List.range n).drop (k + 1)).map f).prod * f n := by
      intro k hk
      rw [List.range_succ, List.drop_append_of_le_length (by simpa using (mem_range.mp hk)), List.map_append,
        List.prod_append, List.map_singleton, List.prod_singleton]
    have hn : (((List.range (n + 1)).drop (n + 1)).map f).prod = 1 := by
      rw [List.drop_eq_nil_of_le (by simp)]; rfl
    rw [sum_range_succ, hn, mul_one, sum_congr rfl fun k hk => by rw [hs k hk, ← mul_assoc], ← sum_mul, ← ih]
    rw [List.range_succ, List.map_append, List.map_append, List.prod_append, List.prod_append, List.map_singleton,
      List.map_singleton, List.prod_singleton, List.prod_singleton]
    noncomm_ring

/-! ### The bound of a leg on the torus -/

namespace TermLabels

open Leg

variable {L r₀ : ℕ} [NeZero L] (kS : ℕ) (Z : Finset (Site L))

/-- The radius added by one residual event: the cone of its support has diameter at most `(2 F + 1) r₀`. -/
theorem reach_supp_subset_thicken {i : Finset (Site L)} {B : Finset (Site L)} {ρ : ℕ} (hB : B ⊆ thicken Z ρ)
    (hd : ¬ Disjoint ((torusLabels L r₀).reach (suzuki (numColors r₀) kS) ((torusLabels L r₀).supp i)) B) :
    (torusLabels L r₀).reach (suzuki (numColors r₀) kS) ((torusLabels L r₀).supp i) ⊆
      thicken Z (ρ + (2 * (suzuki (numColors r₀) kS).length + 1) * r₀) := by
  obtain ⟨x, hxR, hxB⟩ := not_disjoint_iff.mp hd
  have hR := torusLabels.reach_subset (L := L) (suzuki (numColors r₀) kS) ((torusLabels L r₀).supp i)
  obtain ⟨s', hs', hxs'⟩ := mem_thicken.mp (hR hxR)
  obtain ⟨z, hz, hxz⟩ := mem_thicken.mp (hB hxB)
  intro y hy
  obtain ⟨s, hs, hys⟩ := mem_thicken.mp (hR hy)
  have hss' := torusLabels.diamLE_supp i s hs s' hs'
  refine mem_thicken.mpr ⟨z, hz, ?_⟩
  have h1 := Site.dist_triangle y s z
  have h2 := Site.dist_triangle s s' z
  have h3 := Site.dist_triangle s' x z
  have h4 := Site.dist_comm s' x
  have e : (2 * (suzuki (numColors r₀) kS).length + 1) * r₀ =
      (suzuki (numColors r₀) kS).length * r₀ + r₀ + (suzuki (numColors r₀) kS).length * r₀ := by ring
  omega

theorem evBound_subset {B B' : Finset (Site L)} {ρ : ℕ} {e : Ev (Finset (Site L))} (hB : B ⊆ thicken Z ρ)
    (h : (torusLabels L r₀).evBound kS (some B) e = some B') :
    B' ⊆ thicken Z (ρ + if e.isLeft then (2 * (suzuki (numColors r₀) kS).length + 1) * r₀ else 0) := by
  rcases e with ⟨i, m⟩ | m
  · by_cases hd : Disjoint ((torusLabels L r₀).reach (suzuki (numColors r₀) kS) ((torusLabels L r₀).supp i)) B
    · simp [evBound, hd] at h
    · simp only [evBound, hd, if_false, Option.some.injEq] at h
      rw [← h]
      simp only [Sum.isLeft_inl, if_true]
      exact union_subset (hB.trans (thicken_mono Subset.rfl (Nat.le_add_right _ _)))
        (reach_supp_subset_thicken kS Z hB hd)
  · simp only [evBound, Option.some.injEq] at h
    rw [← h]
    simpa using hB

theorem foldl_evBound_subset {d : List (Ev (Finset (Site L)))} :
    ∀ {B B' : Finset (Site L)} {ρ : ℕ}, B ⊆ thicken Z ρ →
      d.foldl ((torusLabels L r₀).evBound kS) (some B) = some B' →
      B' ⊆ thicken Z (ρ + (2 * (suzuki (numColors r₀) kS).length + 1) * r₀ * (d.filter Sum.isLeft).length) := by
  induction d with
  | nil =>
    intro B B' ρ hB h
    simp only [List.foldl_nil, Option.some.injEq] at h
    rw [← h]; simpa using hB
  | cons e d ih =>
    intro B B' ρ hB h
    rw [List.foldl_cons] at h
    cases h₁ : (torusLabels L r₀).evBound kS (some B) e with
    | none => rw [h₁, foldl_evBound_none] at h; exact absurd h (by simp)
    | some B₁ =>
      rw [h₁] at h
      have h2 := ih (evBound_subset kS Z hB h₁) h
      refine h2.trans (thicken_mono Subset.rfl (le_of_eq ?_))
      rcases e with _ | _ <;> simp <;> ring

theorem ivBound_subset {c : List (Ev (Finset (Site L)))} {B B' : Finset (Site L)} {ρ : ℕ} (hB : B ⊆ thicken Z ρ)
    (h : (torusLabels L r₀).ivBound kS (some B) c = some B') :
    B' ⊆ thicken Z (ρ + (2 * (suzuki (numColors r₀) kS).length + 1) * r₀ * (c.filter Sum.isLeft).length) := by
  have h1 := foldl_evBound_subset kS Z hB h
  rwa [List.filter_reverse, List.length_reverse] at h1

theorem foldl_full_subset : ∀ (cl : List (List (Ev (Finset (Site L))))) {B B' : Finset (Site L)} {ρ : ℕ},
    B ⊆ thicken Z ρ →
    cl.foldl (fun oB c => (torusLabels L r₀).ivBound kS (oB.map ((torusLabels L r₀).reach (suzuki (numColors r₀) kS))) c)
      (some B) = some B' →
    B' ⊆ thicken Z (ρ + cl.length * ((suzuki (numColors r₀) kS).length * r₀) +
      (2 * (suzuki (numColors r₀) kS).length + 1) * r₀ * (cl.map fun c => (c.filter Sum.isLeft).length).sum) := by
  intro cl
  induction cl with
  | nil =>
    intro B B' ρ hB h
    simp only [List.foldl_nil, Option.some.injEq] at h
    rw [← h]; simpa using hB
  | cons c cl ih =>
    intro B B' ρ hB h
    rw [List.foldl_cons, Option.map_some] at h
    cases h₁ : (torusLabels L r₀).ivBound kS (some ((torusLabels L r₀).reach (suzuki (numColors r₀) kS) B)) c with
    | none => rw [h₁, foldl_full_none] at h; exact absurd h (by simp)
    | some B₁ =>
      rw [h₁] at h
      have hR : (torusLabels L r₀).reach (suzuki (numColors r₀) kS) B ⊆
          thicken Z (ρ + (suzuki (numColors r₀) kS).length * r₀) :=
        (torusLabels.reach_subset _ B).trans ((thicken_mono hB le_rfl).trans (thicken_thicken_subset Z _ _))
      have h2 := ih (ivBound_subset kS Z hR h₁) h
      refine h2.trans (thicken_mono Subset.rfl (le_of_eq ?_))
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      push_cast
      ring

/-- **The bound of a leg on the torus.** A leg with `k` full steps and `n` residual events lives in the ball of radius
`F r₀ (k + 1) + (2 F + 1) r₀ n` about the slope, `F` the number of stages of the product formula. -/
theorem legBound_subset_thicken {k : ℕ} {ω : LegData (Finset (Site L)) k} {B : Finset (Site L)}
    (h : (torusLabels L r₀).legBound kS Z ω = some B) :
    B ⊆ thicken Z ((k + 1) * ((suzuki (numColors r₀) kS).length * r₀) +
      (2 * (suzuki (numColors r₀) kS).length + 1) * r₀ * legRes ω) := by
  rw [legBound] at h
  cases h₀ : (torusLabels L r₀).ivBound kS (some ((torusLabels L r₀).reach (suzuki (numColors r₀) kS) Z)) ω.2.1 with
  | none => rw [h₀, foldl_full_none] at h; exact absurd h (by simp)
  | some B₀ =>
    rw [h₀] at h
    have h1 := ivBound_subset kS Z (torusLabels.reach_subset _ Z) h₀
    have h2 := foldl_full_subset kS Z _ h1 h
    refine h2.trans (thicken_mono Subset.rfl (le_of_eq ?_))
    rw [List.length_ofFn, legRes, List.map_ofFn, List.sum_ofFn]
    simp only [Function.comp_def]
    ring

end TermLabels

/-! ### The change of a correction -/

namespace Scales

variable {L r₀ : ℕ} (G : Scales L r₀) [NeZero L] {q : ℕ} {b : ℝ} (H : Interaction L q r₀ b) {ν : ℝ → ℂ}
  (hν : RapidKernel ν)

/-- **The change of a correction**: `N⁻¹ V_old⁻¹ (V_new - V_old) N`. -/
theorem corr_op_sub_one (j : ℕ) (Z : Finset (Site L)) :
    (G.corr H hν j Z).op - 1 = ginv ((Restoration.after (G.late j) Z).map (G.stepGate H hν j)) *
      ((G.stepGate H hν j Z).inv * ((G.stepGate H hν (j + 1) Z).op - (G.stepGate H hν j Z).op)) *
        gprod ((Restoration.after (G.late j) Z).map (G.stepGate H hν j)) := by
  set l := (Restoration.after (G.late j) Z).map (G.stepGate H hν j)
  have h1 : (G.corr H hν j Z).op = ginv l * ((G.stepGate H hν j Z).inv * (G.stepGate H hν (j + 1) Z).op) *
      gprod l := rfl
  have h2 : ginv l * gprod l = 1 := ginv_mul_gprod l
  have h3 : (G.stepGate H hν j Z).inv * (G.stepGate H hν j Z).op = 1 := (G.stepGate H hν j Z).inv_op
  rw [h1, mul_sub, h3]
  calc ginv l * ((G.stepGate H hν j Z).inv * (G.stepGate H hν (j + 1) Z).op) * gprod l - 1
      = ginv l * ((G.stepGate H hν j Z).inv * (G.stepGate H hν (j + 1) Z).op) * gprod l - ginv l * gprod l := by
        rw [h2]
    _ = ginv l * ((G.stepGate H hν j Z).inv * (G.stepGate H hν (j + 1) Z).op - 1) * gprod l := by noncomm_ring

/-! ### The families of terms of the steps -/

/-- The terms of the step of `Y` at level `j`, as a family on the labels `torusLabels L r₀`. -/
def stepFamily (j : ℕ) (Y : Finset (Site L)) : Finset (Site L) → Op (Site L) q :=
  fun Y' => if Y' ∈ G.present Y ∧ Y' ⊆ G.region j Y then H.term Y' else 0

/-- The terms of the old step of `Z` that matter: those that both regions contain. -/
def oldFamily (j : ℕ) (Z : Finset (Site L)) : Finset (Site L) → Op (Site L) q :=
  fun Y' => if Y' ∈ G.commonTerms j Z then H.term Y' else 0

/-- The terms of the new step of `Z`. -/
def newFamily (j : ℕ) (Z : Finset (Site L)) : Finset (Site L) → Op (Site L) q := G.stepFamily H (j + 1) Z

theorem terms_stepFamily (j : ℕ) (Y : Finset (Site L)) : (torusLabels L r₀).Terms (G.stepFamily H j Y) b :=
  torusLabels.terms H _

theorem terms_oldFamily (j : ℕ) (Z : Finset (Site L)) : (torusLabels L r₀).Terms (G.oldFamily H j Z) b :=
  torusLabels.terms H _

theorem terms_newFamily (j : ℕ) (Z : Finset (Site L)) : (torusLabels L r₀).Terms (G.newFamily H j Z) b :=
  torusLabels.terms H _

theorem sum_stepFamily (j : ℕ) (Y : Finset (Site L)) : ∑ Y', G.stepFamily H j Y Y' = G.ham H j Y := by
  calc ∑ Y', G.stepFamily H j Y Y' = ∑ Y' ∈ G.present Y, G.stepFamily H j Y Y' :=
        (sum_subset (subset_univ _) fun Y' _ hY' => by simp [stepFamily, hY']).symm
    _ = ∑ Y' ∈ G.present Y, if Y' ⊆ G.region j Y then H.term Y' else 0 :=
        sum_congr rfl fun Y' hY' => by simp [stepFamily, hY']
    _ = G.ham H j Y := by rw [ham, sum_filter]

theorem sum_oldFamily (j : ℕ) (Z : Finset (Site L)) :
    ∑ Y', G.oldFamily H j Z Y' = ∑ Y ∈ G.commonTerms j Z, H.term Y := by
  change ∑ Y' ∈ univ, (if Y' ∈ G.commonTerms j Z then H.term Y' else 0) = _
  rw [sum_ite_mem, univ_inter]

/-- The generator of an old step, from its family. -/
theorem gen_eq_stepFamily (j : ℕ) (Y : Finset (Site L)) :
    G.gen H ν j Y = stepGen ν (∑ Y', G.stepFamily H j Y Y') (H.term Y) := by
  rw [sum_stepFamily]; rfl

/-- The generator of the new step of `Z`, from its family. -/
theorem gen_succ_eq_newFamily (j : ℕ) (Z : Finset (Site L)) :
    G.gen H ν (j + 1) Z = stepGen ν (∑ Y', G.newFamily H j Z Y') (H.term Z) :=
  G.gen_eq_stepFamily H (j + 1) Z

/-- The generator of the old step of `Z` may be computed with the common terms. -/
theorem gen_eq_oldFamily {j : ℕ} {Z : Finset (Site L)} (hZ : Z ∈ G.late j) :
    G.gen H ν j Z = stepGen ν (∑ Y', G.oldFamily H j Z Y') (H.term Z) := by
  funext w
  rw [sum_oldFamily]
  have e : ∀ t, evo (G.ham H j Z + (w : ℂ) • H.term Z) t (H.term Z) =
      evo (∑ Y ∈ G.commonTerms j Z, H.term Y + (w : ℂ) • H.term Z) t (H.term Z) := fun t =>
    G.evo_pathHam_eq H hZ w t
  change flowGen ν (G.ham H j Z + (w : ℂ) • H.term Z) (H.term Z) = _
  simp only [stepGen, flowGen, timeInt, e]

/-- **The old and the new family agree near the slope**: on all labels whose support lies within the distance
`d = ⌊r_j / (200 (r₀ + 1))⌋ r₀` of `Z`. -/
theorem oldFamily_eq_newFamily {j : ℕ} {Z : Finset (Site L)} (hZ : Z ∈ G.late j) {Y : Finset (Site L)}
    (hY : (torusLabels L r₀).supp Y ⊆ thicken Z (G.len j / (200 * (r₀ + 1)) * r₀)) :
    G.oldFamily H j Z Y = G.newFamily H j Z Y := by
  by_cases h0 : H.term Y = 0
  · simp [oldFamily, newFamily, stepFamily, h0]
  have hd := H.range Y h0
  rw [torusLabels.supp_eq hd] at hY
  by_cases hc : Y ∈ G.commonTerms j Z
  · have hc' := mem_filter.mp hc
    simp [oldFamily, newFamily, stepFamily, hc, hc'.1, hc'.2.1]
  · simp only [oldFamily, newFamily, stepFamily, if_neg hc]
    split_ifs with h1
    · exfalso
      have hne : Y.Nonempty := by
        by_contra hne
        rw [not_nonempty_iff_eq_empty] at hne
        subst hne
        exact hc (mem_filter.mpr ⟨h1.1, empty_subset _, empty_subset _⟩)
      obtain ⟨y, hy⟩ := hne
      obtain ⟨x, hx, hxy⟩ := mem_thicken.mp (hY hy)
      have := G.lt_dist_of_notMem H hZ h1.1 h1.2 hc h0 hx hy
      rw [Site.dist_comm] at hxy
      omega
    · rfl

/-- **Only long legs see the difference of the old and the new step.** A leg whose bound radius
`F r₀ (k + 1) + (2 F + 1) r₀ n` is at most `d = ⌊r_j / (200 (r₀ + 1))⌋ r₀` has the same operator for both. -/
theorem legOp_old_eq_new {j : ℕ} {Z : Finset (Site L)} (hZ : Z ∈ G.late j) (kS : ℕ) {k : ℕ}
    (ω : LegData (Finset (Site L)) k)
    (hrad : (k + 1) * ((suzuki (numColors r₀) kS).length * r₀) +
      (2 * (suzuki (numColors r₀) kS).length + 1) * r₀ * Leg.legRes ω ≤ G.len j / (200 * (r₀ + 1)) * r₀)
    (w u : ℝ) : (torusLabels L r₀).legOp (G.oldFamily H j Z) kS Z (H.term Z) w u ω =
      (torusLabels L r₀).legOp (G.newFamily H j Z) kS Z (H.term Z) w u ω := by
  cases hω : (torusLabels L r₀).legBound kS Z ω with
  | none =>
    rw [(G.terms_oldFamily H j Z).legOp_eq_zero (H.support Z) hω u,
      (G.terms_newFamily H j Z).legOp_eq_zero (H.support Z) hω u]
  | some B =>
    have hB := (TermLabels.legBound_subset_thicken kS Z hω).trans (thicken_mono Subset.rfl hrad)
    exact (G.terms_oldFamily H j Z).legOp_congr (G.terms_newFamily H j Z) (H.support Z) hω
      (fun Y hY => G.oldFamily_eq_newFamily H hZ (hY.trans hB)) u

end Scales

end GibbsDepth
