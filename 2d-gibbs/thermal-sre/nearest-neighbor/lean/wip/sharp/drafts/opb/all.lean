import GibbsDepth.LegWords
import GibbsDepth.ThermalList
import GibbsDepth.StepWords
import GibbsDepth.GateSums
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

/-! ### The configurations of a correction (GW1)

The correction is `N⁻¹ V_old⁻¹ V_new N`. All steps are cut into `B` bins (`prop_one_eq_bins`), and every bin is
`Y U` with the dense truncated main propagator `U = U(1 / B)` and the propagator `Y` of the letters
(`Terms.hasSum_bin`). The bin steps `t` of `V_new N` are, in the order of time, the bins of `Z` and then the bins of the
steps after `Z` that the correction meets (`binSteps`).

**Near and far letters.** A letter is NEAR if the ball of radius `letterRad` about its slope (a bound of its support
computed from the counts of the letter) lies in the zone of the level-`i` block of its step, i.e. `letterRad + r₀ ≤
side_i / 8`, and FAR otherwise. With the propagator `1 + N_t` of the near letters (the words of near letters,
`nearProp`) and the far part `Far_t` (the words with a far letter), `Y_t = 1 + N_t + Far_t`, so
`Y_t U_t = (1 + F'_t) U'_t` with `U'_t = (1 + N_t) U_t` (supported in the zone of the block of `t`) and
`F'_t = Far_t (1 + N_t)⁻¹`. With `D'_{≥t} = U'_t U'_{t+1} ⋯` the interaction picture gives
`∏_t (Y_t U_t) = D'_{≥0} ∏_t (1 + F̂'_t)`, `F̂'_t = D'_{≥t}⁻¹ F'_t D'_{≥t}`. The near parts and the dense factors are the
same for the old and the new step of `Z` (they lie where the two families agree), so `D'_{≥0}` cancels:
`corr - 1 = (∏_{t, reversed} (1 + F̂'_t^old)⁻¹) ∑_{t* bin of Z} (∏_{t < t*} (1 + F̂'_t^new)) (F̂'^new_{t*} - F̂'^old_{t*})
(∏_{t > t*} (1 + F̂'_t^old))`, with `(1 + F̂')⁻¹ = ∑_m (-F̂')^m`. Inside the marked bin the far word telescopes once
more over its letters. A configuration chooses the marked bin and, for every bin step, the factors `F'` of its inverse
slot (a list: the power `m`) and of its forward slot (none or one); every factor is a pair (a word with a far letter, a
word of near letters of the inverse series `(1 + N_t)⁻¹`). Every slot is conjugated by `D'_{≥t}`: only FAR letters are
conjugated, and their rarity pays for the dense blocks of the conjugation (LEG.md §8). -/

/-- The parameters of the expansion of a correction: the order `kS` of the product formula, the step `a` of the frame,
the cut-offs `c` of the main part, the number `B` of bins, the level `i` of the blocks. -/
structure GateParams where
  kS : ℕ
  a : ℝ
  c : Cuts
  B : ℕ
  i : ℕ

/-- The steps after `Z` whose regions lie in the support of the correction. They contain all steps that the
correction meets (`hit`), so the correction may be computed with them. -/
def gateSteps (j : ℕ) (Z : Finset (Site L)) : List (Finset (Site L)) :=
  (Restoration.after (G.late j) Z).filter fun Y => decide (G.region j Y ⊆ (G.corr H hν j Z).supp)

/-- **The bin steps** of a correction in the order of time: the bins of `Z`, then the bins of the steps after `Z`.
The first `B` entries are the bins of `Z`. -/
def binSteps (B j : ℕ) (Z : Finset (Site L)) : List (Finset (Site L) × ℕ) :=
  (Z :: G.gateSteps H hν j Z).flatMap fun Y => (List.range B).map fun β => (Y, β)

/-- The family of terms of a bin step `t = (Y, β)`: the family of the step of `Y` with the term `(β / B) P` added at
the label `Y`. For the bins of `Z` the flag `new` selects the new family, otherwise the old family (the common terms). -/
def binFam (B j : ℕ) (Z : Finset (Site L)) (new : Bool) (t : Finset (Site L) × ℕ) :
    Finset (Site L) → Op (Site L) q :=
  TermLabels.binFamily (if t.1 = Z then (if new then G.newFamily H j Z else G.oldFamily H j Z)
    else G.stepFamily H j t.1) t.1 ((t.2 : ℝ) / B) (H.term t.1)

variable (prm : GateParams)

/-- The number of stages of the product formula. -/
def nStages : ℕ := (suzuki (numColors r₀) prm.kS).length

/-- **The radius of a letter**, computed from its counts: the cone of the main part, and for a leg the bound of
`legBound_subset_thicken` (`k` full steps, `n` residual events). -/
def letterRad : Leg.GLetter (Finset (Site L)) → ℕ
  | Sum.inl x => max ((prm.c.K₀ + 1) * (nStages (r₀ := r₀) prm * r₀))
      ((x.2.1.2.1 + 1) * (nStages (r₀ := r₀) prm * r₀) + (2 * nStages (r₀ := r₀) prm + 1) * r₀ * Leg.legRes x.2.1.2.2)
  | Sum.inr _ => (prm.c.K₀ + 1) * (nStages (r₀ := r₀) prm * r₀)

/-- A letter is **far** if its ball may leave the zone of the level-`i` block of its step. -/
def IsFar (x : Leg.GLetter (Finset (Site L))) : Prop := G.side prm.i / 8 < letterRad (r₀ := r₀) prm x + r₀

instance (x : Leg.GLetter (Finset (Site L))) : Decidable (G.IsFar prm x) := by unfold IsFar; infer_instance

/-- The coefficients of the main generator of a bin step. -/
def binMain (j : ℕ) (Z : Finset (Site L)) (new : Bool) (t : Finset (Site L) × ℕ) : ℕ → Op (Site L) q :=
  (torusLabels L r₀).Dmain (G.binFam H prm.B j Z new t) prm.kS t.1 (H.term t.1) ν prm.a prm.c

/-- The letter operators of a bin step. -/
def binLetter (j : ℕ) (Z : Finset (Site L)) (new : Bool) (t : Finset (Site L) × ℕ) :
    Leg.GLetter (Finset (Site L)) → Op (Site L) q :=
  (torusLabels L r₀).glOp (G.binFam H prm.B j Z new t) prm.kS t.1 (H.term t.1) ν prm.a prm.c

/-- The coefficient of a word with a far letter (zero if all its letters are near). -/
def farCoef (w : List (Leg.GLetter (Finset (Site L)))) : ℝ :=
  if ∃ x ∈ w, G.IsFar prm x then IntervalDyson.coef Leg.glDeg (1 / prm.B) w else 0

/-- The coefficient of a word of the inverse series of the near letters (zero if a letter is far). -/
def nearInvCoef (w : List (Leg.GLetter (Finset (Site L)))) : ℝ :=
  if ∀ x ∈ w, ¬ G.IsFar prm x then (-1) ^ w.length * IntervalDyson.coef Leg.glDeg (1 / prm.B) w else 0

/-- The propagator `1 + N_t` of the near letters of a bin step. -/
def nearProp (j : ℕ) (Z : Finset (Site L)) (t : Finset (Site L) × ℕ) : Op (Site L) q :=
  ∑' w : List (Leg.GLetter (Finset (Site L))),
    (if ∀ x ∈ w, ¬ G.IsFar prm x then IntervalDyson.coef Leg.glDeg (1 / prm.B) w else 0) •
      (w.map (G.binLetter H (ν := ν) prm j Z false t)).prod

/-- Its inverse `(1 + N_t)⁻¹`. -/
def nearPropInv (j : ℕ) (Z : Finset (Site L)) (t : Finset (Site L) × ℕ) : Op (Site L) q :=
  ∑' w : List (Leg.GLetter (Finset (Site L))),
    G.nearInvCoef prm w • (w.map (G.binLetter H (ν := ν) prm j Z false t)).reverse.prod

/-- The dense factor `U'_t = (1 + N_t) U(1 / B)` of a bin step (old family for the bins of `Z`; it is the same for
the new one). -/
def binU (j : ℕ) (Z : Finset (Site L)) (t : Finset (Site L) × ℕ) : Op (Site L) q :=
  G.nearProp H (ν := ν) prm j Z t * truncProp (G.binMain H (ν := ν) prm j Z false t) prm.c.N (1 / prm.B)

/-- The inverse `U'_t⁻¹ = Ũ(1 / B) (∑_m Q(1 / B) ^ m) (1 + N_t)⁻¹` of the dense factor of a bin step. -/
def binUinv (j : ℕ) (Z : Finset (Site L)) (t : Finset (Site L) × ℕ) : Op (Site L) q :=
  truncInv (G.binMain H (ν := ν) prm j Z false t) prm.c.N (1 / prm.B) *
    (∑' m : ℕ, defectSum (G.binMain H (ν := ν) prm j Z false t) prm.c.N (1 / prm.B) ^ m) *
      G.nearPropInv H (ν := ν) prm j Z t

/-- **The conjugation by the dense factors from the bin step number `k` on**: `D'_{≥k}⁻¹ X D'_{≥k}`. -/
def conjAt (j : ℕ) (Z : Finset (Site L)) (k : ℕ) (X : Op (Site L) q) : Op (Site L) q :=
  (((G.binSteps H hν prm.B j Z).drop k).reverse.map (G.binUinv H (ν := ν) prm j Z)).prod * X *
    (((G.binSteps H hν prm.B j Z).drop k).map (G.binU H (ν := ν) prm j Z)).prod

end Scales

/-- A factor `F'` of a slot: a word with a far letter and a word of the inverse series of the near letters. -/
abbrev FWord (ι : Type*) := List (Leg.GLetter ι) × List (Leg.GLetter ι)

/-- **A configuration of a correction** with `n` bin steps, the first `B` of them the bins of `Z`. `mark` is the marked
bin step (a bin of `Z`: the coefficient vanishes otherwise), `pos` the marked letter in the far word of the marked slot,
`new` the sign of the marked letter (new `+`, old `-`), `inv k` the factors of `(-F̂'_k)^m` of the inverse slot, `fwd k`
the factor of the forward slot (`none` for `1`; at `mark` the marked factor, which must be present). -/
structure GateConfig (ι : Type*) (n : ℕ) where
  mark : Fin n
  pos : ℕ
  new : Bool
  inv : Fin n → List (FWord ι)
  fwd : Fin n → Option (FWord ι)

namespace Scales

variable {L r₀ : ℕ} (G : Scales L r₀) [NeZero L] {q : ℕ} {b : ℝ} (H : Interaction L q r₀ b) {ν : ℝ → ℂ}
  (hν : RapidKernel ν) (prm : GateParams)

/-- The coefficient of a factor `F'`. -/
def pairCoef (p : FWord (Finset (Site L))) : ℝ := G.farCoef prm p.1 * G.nearInvCoef prm p.2

/-- **The coefficient of a configuration**: the sign `(-1) ^ m` and the coefficients of the factors of every inverse
slot, the coefficients of the forward factors, the sign of the marked letter, and zero unless the marked bin is a bin of
`Z` and its marked letter exists. -/
def gateCoef {n : ℕ} (x : GateConfig (Finset (Site L)) n) : ℂ :=
  ((match x.fwd x.mark with
    | some p => if (x.mark : ℕ) < prm.B ∧ x.pos < p.1.length then (if x.new then 1 else -1) else 0
    | none => 0) : ℂ) *
    (∏ k, (((-1 : ℝ) ^ (x.inv k).length * ((x.inv k).map (G.pairCoef prm)).prod : ℝ) : ℂ)) *
    ∏ k, ((match x.fwd k with | some p => G.pairCoef prm p | none => 1 : ℝ) : ℂ)

/-- The operator of a factor `F'` of the bin step `t`, before the conjugation. -/
def pairOp (j : ℕ) (Z : Finset (Site L)) (new : Bool) (t : Finset (Site L) × ℕ) (p : FWord (Finset (Site L))) :
    Op (Site L) q :=
  (p.1.map (G.binLetter H (ν := ν) prm j Z new t)).prod *
    (p.2.map (G.binLetter H (ν := ν) prm j Z false t)).reverse.prod

/-- The bin step number `k`. -/
def stepAt (j : ℕ) (Z : Finset (Site L)) (k : ℕ) : Finset (Site L) × ℕ := (G.binSteps H hν prm.B j Z).getD k (Z, 0)

/-- The inverse slot `k` of a configuration as an operator, before the conjugation: the product of its factors. -/
def invOp (j : ℕ) (Z : Finset (Site L)) {n : ℕ} (x : GateConfig (Finset (Site L)) n) (k : Fin n) : Op (Site L) q :=
  ((x.inv k).map (G.pairOp H (ν := ν) prm j Z false (G.stepAt H hν prm j Z k))).prod

/-- The forward slot `k` of a configuration as an operator, before the conjugation: new letters before the marked
bin, old letters after it, and in the marked bin old letters before the marked one, the marked letter (new or old) and
new letters after it. -/
def fwdOp (j : ℕ) (Z : Finset (Site L)) {n : ℕ} (x : GateConfig (Finset (Site L)) n) (k : Fin n) : Op (Site L) q :=
  let t := G.stepAt H hν prm j Z k
  match x.fwd k with
  | none => 1
  | some p =>
    if k < x.mark then G.pairOp H (ν := ν) prm j Z true t p
    else if x.mark < k then G.pairOp H (ν := ν) prm j Z false t p
    else ((p.1.take x.pos).map (G.binLetter H (ν := ν) prm j Z false t)).prod *
      (((p.1.drop x.pos).take 1).map (G.binLetter H (ν := ν) prm j Z x.new t)).prod *
      ((p.1.drop (x.pos + 1)).map (G.binLetter H (ν := ν) prm j Z true t)).prod *
      (p.2.map (G.binLetter H (ν := ν) prm j Z false t)).reverse.prod

/-- **The operator of a configuration**: the conjugated inverse slots in the reversed order of time, then the
conjugated forward slots in the order of time. -/
def gateWord (j : ℕ) (Z : Finset (Site L)) {n : ℕ} (x : GateConfig (Finset (Site L)) n) : Op (Site L) q :=
  ((List.finRange n).reverse.map fun k : Fin n => G.conjAt H hν prm j Z k (G.invOp H hν prm j Z x k)).prod *
    ((List.finRange n).map fun k : Fin n => G.conjAt H hν prm j Z k (G.fwdOp H hν prm j Z x k)).prod

end Scales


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

/-! ### The correction as a product over bin steps -/

namespace Scales

variable {L r₀ : ℕ} (G : Scales L r₀) [NeZero L] {q : ℕ} {b : ℝ} (H : Interaction L q r₀ b) {ν : ℝ → ℂ}
  (hν : RapidKernel ν) (prm : GateParams)

theorem stepGate_succ_op_eq (j : ℕ) (Z : Finset (Site L)) :
    (G.stepGate H hν (j + 1) Z).op = prop (stepGen ν (∑ i, G.stepFam H j Z true Z i) (H.term Z)) 1 := by
  change prop (G.gen H ν (j + 1) Z) 1 = _
  rw [G.gen_succ_eq_newFamily H j Z, stepFam, if_pos rfl, if_pos rfl]

theorem stepGate_op_eq {j : ℕ} {Z : Finset (Site L)} (hZ : Z ∈ G.late j) (new : Bool) {Y : Finset (Site L)}
    (hY : Y = Z ∧ new = false ∨ Y ≠ Z) :
    (G.stepGate H hν j Y).op = prop (stepGen ν (∑ i, G.stepFam H j Z new Y i) (H.term Y)) 1 := by
  change prop (G.gen H ν j Y) 1 = _
  rcases hY with ⟨rfl, rfl⟩ | hY
  · rw [G.gen_eq_oldFamily H hZ, stepFam, if_pos rfl]
    simp
  · rw [G.gen_eq_stepFamily H j Y, stepFam, if_neg hY]

theorem stepGate_inv_eq {j : ℕ} {Z : Finset (Site L)} (hZ : Z ∈ G.late j) (Y : Finset (Site L)) :
    (G.stepGate H hν j Y).inv = propInv (stepGen ν (∑ i, G.stepFam H j Z false Y i) (H.term Y)) 1 := by
  change propInv (G.gen H ν j Y) 1 = _
  by_cases hY : Y = Z
  · subst hY
    rw [G.gen_eq_oldFamily H hZ, stepFam, if_pos rfl]
    simp
  · rw [G.gen_eq_stepFamily H j Y, stepFam, if_neg hY]

/-- A product over the bin steps is a product over the steps and their bins. -/
theorem prod_binSteps {M : Type*} [Monoid M] (B j : ℕ) (Z : Finset (Site L)) (f : Finset (Site L) × ℕ → M) :
    ((G.binSteps H hν B j Z).map f).prod =
      ((Z :: G.gateSteps H hν j Z).map fun Y => ((List.range B).map fun β => f (Y, β)).prod).prod := by
  rw [binSteps, List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map]
  simp only [List.map_map, Function.comp_def]

theorem prod_binSteps_reverse {M : Type*} [Monoid M] (B j : ℕ) (Z : Finset (Site L))
    (f : Finset (Site L) × ℕ → M) :
    ((G.binSteps H hν B j Z).reverse.map f).prod =
      ((Z :: G.gateSteps H hν j Z).reverse.map fun Y =>
        ((List.range B).reverse.map fun β => f (Y, β)).prod).prod := by
  rw [binSteps, List.reverse_flatMap, List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map]
  simp only [List.map_map, Function.comp_def, ← List.map_reverse]

/-- **The change of a correction as a product over its bin steps.** -/
theorem corr_sub_one_eq_bins {j : ℕ} {Z : Finset (Site L)} (hZ : Z ∈ G.late j) {B : ℕ} (hB : 0 < B) :
    (G.corr H hν j Z).op - 1 =
      ((G.binSteps H hν B j Z).reverse.map (G.binPropInv H (ν := ν) B j Z)).prod *
        (((G.binSteps H hν B j Z).map (G.binProp H (ν := ν) B j Z true)).prod -
          ((G.binSteps H hν B j Z).map (G.binProp H (ν := ν) B j Z false)).prod) := by
  set g := G.stepGate H hν j with hg
  set l := G.gateSteps H hν j Z with hl
  have hne : ∀ Y ∈ l, Y ≠ Z := fun Y hY => G.ne_of_mem_gateSteps H hν hY
  have hV : ∀ (new : Bool), ((G.binSteps H hν B j Z).map (G.binProp H (ν := ν) B j Z new)).prod =
      prop (stepGen ν (∑ i, G.stepFam H j Z new Z i) (H.term Z)) 1 * gprod (l.map g) := by
    intro new
    rw [prod_binSteps, List.map_cons, List.prod_cons, G.prop_stepGen_bins H hν j Z new Z hB, gprod, List.map_map]
    congr 2
    refine List.map_congr_left fun Y hY => ?_
    rw [Function.comp_apply, ← G.prop_stepGen_bins H hν j Z new Y hB,
      G.stepGate_op_eq H hν hZ new (Or.inr (hne Y hY))]
  have hVi : ((G.binSteps H hν B j Z).reverse.map (G.binPropInv H (ν := ν) B j Z)).prod =
      ginv (l.map g) * (g Z).inv := by
    rw [prod_binSteps_reverse, List.reverse_cons, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, ← G.propInv_stepGen_bins H hν j Z Z hB, ← G.stepGate_inv_eq H hν hZ Z, ginv,
      ← List.map_reverse, List.map_map]
    congr 2
    refine List.map_congr_left fun Y _ => ?_
    rw [Function.comp_apply, ← G.propInv_stepGen_bins H hν j Z Y hB, ← G.stepGate_inv_eq H hν hZ Y]
  rw [hV true, hV false, hVi, ← G.stepGate_succ_op_eq H hν j Z,
    ← G.stepGate_op_eq H hν hZ false (Or.inl ⟨rfl, rfl⟩), G.corr_op_gateSteps H hν j Z]
  have h1 : ginv (l.map g) * ((g Z).inv * (g Z).op) * gprod (l.map g) = 1 := by
    rw [(g Z).inv_op, mul_one, ginv_mul_gprod]
  calc ginv (l.map g) * ((g Z).inv * (G.stepGate H hν (j + 1) Z).op) * gprod (l.map g) - 1
      = ginv (l.map g) * ((g Z).inv * (G.stepGate H hν (j + 1) Z).op) * gprod (l.map g) -
          ginv (l.map g) * ((g Z).inv * (g Z).op) * gprod (l.map g) := by rw [h1]
    _ = _ := by noncomm_ring

end Scales

/-! ### Dyson coefficients -/

/-- The weights of the monomials on a simplex are submultiplicative. -/
theorem simplexWeight_append_le (m₁ m₂ : List ℕ) :
    simplexWeight (m₁ ++ m₂) ≤ simplexWeight m₁ * simplexWeight m₂ := by
  induction m₂ using List.reverseRecOn with
  | nil => simp
  | append_singleton m₂ a ih =>
    rw [← List.append_assoc, simplexWeight_concat, simplexWeight_concat, List.length_append, List.sum_append]
    have h1 : ((m₁.length + m₂.length + 1 + (m₁.sum + m₂.sum + a) : ℕ) : ℝ)⁻¹ ≤
        ((m₂.length + 1 + (m₂.sum + a) : ℕ) : ℝ)⁻¹ :=
      inv_anti₀ (by exact_mod_cast (by omega : 0 < m₂.length + 1 + (m₂.sum + a)))
        (by exact_mod_cast (by omega))
    calc _ ≤ simplexWeight m₁ * simplexWeight m₂ * ((m₂.length + 1 + (m₂.sum + a) : ℕ) : ℝ)⁻¹ :=
          mul_le_mul ih h1 (by positivity) (mul_nonneg (simplexWeight_nonneg _) (simplexWeight_nonneg _))
      _ = _ := by rw [mul_assoc]

/-- The absolute values of the Dyson coefficients are submultiplicative at a letter. -/
theorem abs_coef_append_cons_le {α : Type*} (deg : α → ℕ) (t : ℝ) (w₁ : List α) (a : α) (w₂ : List α) :
    |IntervalDyson.coef deg t (w₁ ++ a :: w₂)| ≤
      |IntervalDyson.coef deg t w₁| * |IntervalDyson.coef deg t [a]| * |IntervalDyson.coef deg t w₂| := by
  simp only [IntervalDyson.coef, abs_mul, abs_pow, abs_of_nonneg (simplexWeight_nonneg _)]
  have h1 := simplexWeight_append_le (w₁.map deg) ((a :: w₂).map deg)
  have h2 := simplexWeight_append_le [deg a] (w₂.map deg)
  have e : (w₁ ++ a :: w₂).length + ((w₁ ++ a :: w₂).map deg).sum =
      (w₁.length + (w₁.map deg).sum) + ([a].length + ([a].map deg).sum) + (w₂.length + (w₂.map deg).sum) := by
    simp only [List.length_append, List.length_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, List.length_nil, List.map_nil, List.sum_nil]
    ring
  rw [e, pow_add, pow_add, List.map_append]
  have h3 : simplexWeight (w₁.map deg ++ (a :: w₂).map deg) ≤
      simplexWeight (w₁.map deg) * (simplexWeight ([a].map deg) * simplexWeight (w₂.map deg)) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 (simplexWeight_nonneg _))
  have h4 : 0 ≤ |t| ^ (w₁.length + (w₁.map deg).sum) * |t| ^ ([a].length + ([a].map deg).sum) *
      |t| ^ (w₂.length + (w₂.map deg).sum) := by positivity
  calc _ ≤ |t| ^ (w₁.length + (w₁.map deg).sum) * |t| ^ ([a].length + ([a].map deg).sum) *
        |t| ^ (w₂.length + (w₂.map deg).sum) *
          (simplexWeight (w₁.map deg) * (simplexWeight ([a].map deg) * simplexWeight (w₂.map deg))) :=
        mul_le_mul_of_nonneg_left h3 h4
    _ = _ := by ring

/-! ### The letters of a bin step -/

namespace Scales

variable {L r₀ : ℕ} (G : Scales L r₀) [NeZero L] {q : ℕ} {b : ℝ} (H : Interaction L q r₀ b) {ν : ℝ → ℂ}
  (hν : RapidKernel ν) (prm : GateParams)

/-- The new and the old family of a bin step of `Z` agree on all labels near `Z`. -/
theorem binFam_agree {j : ℕ} {Z : Finset (Site L)} (hZ : Z ∈ G.late j) {B : ℕ} {t : Finset (Site L) × ℕ}
    (ht : t.1 = Z) {Y : Finset (Site L)}
    (hY : (torusLabels L r₀).supp Y ⊆ thicken Z (G.len j / (200 * (r₀ + 1)) * r₀)) :
    G.binFam H B j Z true t Y = G.binFam H B j Z false t Y := by
  subst ht
  have h1 : (torusLabels L r₀).supp t.1 ⊆ thicken t.1 (G.len j / (200 * (r₀ + 1)) * r₀) :=
    (torusLabels.supp_subset t.1).trans (subset_thicken t.1 _)
  simp only [binFam, TermLabels.binFamily, if_true, Bool.false_eq_true, if_false]
  by_cases hYZ : Y = t.1
  · subst hYZ
    rw [Function.update_self, Function.update_self, G.oldFamily_eq_newFamily H hZ h1]
  · rw [Function.update_of_ne hYZ, Function.update_of_ne hYZ, G.oldFamily_eq_newFamily H hZ hY]

theorem binFam_eq_of_ne {j : ℕ} {Z : Finset (Site L)} {B : ℕ} {t : Finset (Site L) × ℕ} (ht : t.1 ≠ Z) :
    G.binFam H B j Z true t = G.binFam H B j Z false t := by
  simp only [binFam, if_neg ht]

/-- The new and the old coefficients of the main generator of a bin step agree. -/
theorem binMain_eq {j : ℕ} {Z : Finset (Site L)} (hZ : Z ∈ G.late j)
    (hmain : (prm.c.K₀ + 1) * (nStages (r₀ := r₀) prm * r₀) ≤ G.len j / (200 * (r₀ + 1)) * r₀)
    (t : Finset (Site L) × ℕ) :
    G.binMain H (ν := ν) prm j Z true t = G.binMain H (ν := ν) prm j Z false t := by
  by_cases ht : t.1 = Z
  · rw [binMain, binMain]
    refine (G.terms_binFam H prm.B j Z true t).Dmain_congr (G.terms_binFam H prm.B j Z false t) (H.support t.1)
      prm.c fun Y hY => G.binFam_agree H hZ ht (hY.trans ?_)
    rw [ht]
    exact (torusLabels.iterate_reach_subset (suzuki (numColors r₀) prm.kS) (prm.c.K₀ + 1) Z).trans
      (thicken_mono Subset.rfl hmain)
  · rw [binMain, binMain, G.binFam_eq_of_ne H ht]

/-- **Locality of a letter.** The new and the old letters of a bin step agree if the leg of the letter stays within the
distance where the two families agree. -/
theorem binLetter_eq {j : ℕ} {Z : Finset (Site L)} (hZ : Z ∈ G.late j)
    (hmain : (prm.c.K₀ + 1) * (nStages (r₀ := r₀) prm * r₀) ≤ G.len j / (200 * (r₀ + 1)) * r₀)
    (t : Finset (Site L) × ℕ) {x : Leg.GLetter (Finset (Site L))}
    (hx : ∀ y, x = Sum.inl y → (y.2.1.2.1 + 1) * (nStages (r₀ := r₀) prm * r₀) +
      (2 * nStages (r₀ := r₀) prm + 1) * r₀ * Leg.legRes y.2.1.2.2 ≤ G.len j / (200 * (r₀ + 1)) * r₀) :
    G.binLetter H (ν := ν) prm j Z true t x = G.binLetter H (ν := ν) prm j Z false t x := by
  by_cases ht : t.1 = Z
  · have hF := G.terms_binFam H prm.B j Z true t
    have hF' := G.terms_binFam H prm.B j Z false t
    have hcone : ∀ Y, (torusLabels L r₀).supp Y ⊆
        ((torusLabels L r₀).reach (suzuki (numColors r₀) prm.kS))^[prm.c.K₀ + 1] t.1 →
          G.binFam H prm.B j Z true t Y = G.binFam H prm.B j Z false t Y := fun Y hY =>
      G.binFam_agree H hZ ht (hY.trans (by
        rw [ht]
        exact (torusLabels.iterate_reach_subset (suzuki (numColors r₀) prm.kS) (prm.c.K₀ + 1) Z).trans
          (thicken_mono Subset.rfl hmain)))
    rcases x with y | y
    · have h1 := hx y rfl
      rw [binLetter, binLetter]
      cases hp : (torusLabels L r₀).legBound prm.kS t.1 y.2.1.2.2 with
      | none =>
        rw [hF.glOp_inl_eq_zero (H.support t.1) prm.c hp, hF'.glOp_inl_eq_zero (H.support t.1) prm.c hp]
      | some B =>
        have h2 := (TermLabels.legBound_subset_thicken prm.kS t.1 hp).trans (thicken_mono Subset.rfl h1)
        rw [ht] at h2
        exact hF.glOp_congr_inl hF' (H.support t.1) prm.c hcone hp fun Y hY =>
          G.binFam_agree H hZ ht (hY.trans h2)
    · rw [binLetter, binLetter]
      exact hF.glOp_inr_congr hF' (H.support t.1) prm.c hcone y
  · rw [binLetter, binLetter, G.binFam_eq_of_ne H ht]

omit [NeZero L] in
/-- The leg of a near letter stays within the distance where the two families agree. -/
theorem near_radius_le {j : ℕ} (hzone : 4 * G.side prm.i ≤ G.len j / (200 * (r₀ + 1)) * r₀)
    {x : Leg.GLetter (Finset (Site L))} (hx : ¬ G.IsFar prm x) : ∀ y, x = Sum.inl y →
      (y.2.1.2.1 + 1) * (nStages (r₀ := r₀) prm * r₀) +
        (2 * nStages (r₀ := r₀) prm + 1) * r₀ * Leg.legRes y.2.1.2.2 ≤ G.len j / (200 * (r₀ + 1)) * r₀ := by
  rintro y rfl
  have h1 := not_lt.mp hx
  have h2 := le_max_right ((prm.c.K₀ + 1) * (nStages (r₀ := r₀) prm * r₀))
    ((y.2.1.2.1 + 1) * (nStages (r₀ := r₀) prm * r₀) +
      (2 * nStages (r₀ := r₀) prm + 1) * r₀ * Leg.legRes y.2.1.2.2)
  have h3 : letterRad (r₀ := r₀) prm (Sum.inl y : Leg.GLetter (Finset (Site L))) =
      max ((prm.c.K₀ + 1) * (nStages (r₀ := r₀) prm * r₀))
        ((y.2.1.2.1 + 1) * (nStages (r₀ := r₀) prm * r₀) +
          (2 * nStages (r₀ := r₀) prm + 1) * r₀ * Leg.legRes y.2.1.2.2) := rfl
  rw [h3] at h1
  have h4 := Nat.div_le_self (G.side prm.i) 8
  omega

section Bin
variable {j : ℕ} {Z : Finset (Site L)} {t : Finset (Site L) × ℕ} {new : Bool}

include hν in
/-- The letters of a bin step are absolutely summable at the radius `1 / B`. -/
theorem summable_letters (ha : 0 < prm.a) (hτ : ∑ i ∈ range (2 * prm.c.N + 1), |(1 / prm.B : ℝ)| ^ i *
    ‖defectPart (G.binMain H (ν := ν) prm j Z new t) prm.c.N i‖ ≤ 1 / 2) :
    Summable fun x => ‖G.binLetter H (ν := ν) prm j Z new t x‖ * |(1 / prm.B : ℝ)| ^ Leg.glDeg x := by
  have hh := G.terms_binFam H prm.B j Z new t
  have hb := binFam_strength_nonneg H prm.B t
  have h1 := (StepWords.hasSum_letters_at (nw := prm.c.nw) (s := |(1 / prm.B : ℝ)|) norm_one_matrix_le
    (hh.hasSum_rest prm.c hb prm.kS (H.support t.1) (H.hermitian t.1) hν ha |(1 / prm.B : ℝ)|)
    (hh.summable_stepLeg hb prm.kS (H.support t.1) hν ha |(|(1 / prm.B : ℝ)|)|)
    (by rw [abs_abs]; exact hτ.trans_lt (by norm_num))).2
  simpa only [abs_abs] using h1

include hν in
/-- The words of a bin step are absolutely summable with the norms of their letters. -/
theorem summable_wordNorms (ha : 0 < prm.a) (hτ : ∑ i ∈ range (2 * prm.c.N + 1), |(1 / prm.B : ℝ)| ^ i *
    ‖defectPart (G.binMain H (ν := ν) prm j Z new t) prm.c.N i‖ ≤ 1 / 2) :
    Summable fun w : List (Leg.GLetter (Finset (Site L))) =>
      |IntervalDyson.coef Leg.glDeg (1 / prm.B) w| *
        (w.map fun x => ‖G.binLetter H (ν := ν) prm j Z new t x‖).prod :=
  (IntervalDyson.tsum_words_le (fun _ => norm_nonneg _) (G.summable_letters H hν prm ha hτ)).1

omit [NeZero L] in
theorem abs_farCoef_le (w : List (Leg.GLetter (Finset (Site L)))) :
    |G.farCoef prm w| ≤ |IntervalDyson.coef Leg.glDeg (1 / prm.B) w| := by
  rw [farCoef]
  split_ifs
  · exact le_rfl
  · rw [abs_zero]; exact abs_nonneg _

omit [NeZero L] in
theorem abs_nearInvCoef_le (w : List (Leg.GLetter (Finset (Site L)))) :
    |G.nearInvCoef prm w| ≤ |IntervalDyson.coef Leg.glDeg (1 / prm.B) w| := by
  rw [nearInvCoef]
  split_ifs
  · rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  · rw [abs_zero]; exact abs_nonneg _

/-- The propagator of all letters of a bin step. -/
def letterSum (j : ℕ) (Z : Finset (Site L)) (new : Bool) (t : Finset (Site L) × ℕ) : Op (Site L) q :=
  ∑' w : List (Leg.GLetter (Finset (Site L))), IntervalDyson.coef Leg.glDeg (1 / prm.B) w •
    (w.map (G.binLetter H (ν := ν) prm j Z new t)).prod

/-- The far part of a bin step: the words with a far letter. -/
def farSum (j : ℕ) (Z : Finset (Site L)) (new : Bool) (t : Finset (Site L) × ℕ) : Op (Site L) q :=
  ∑' w : List (Leg.GLetter (Finset (Site L))), G.farCoef prm w •
    (w.map (G.binLetter H (ν := ν) prm j Z new t)).prod

include hν in
/-- **A bin step** is the propagator of its letters times its truncated main propagator. -/
theorem binProp_eq_letterSum (ha : 0 < prm.a) (hτ : ∑ i ∈ range (2 * prm.c.N + 1), |(1 / prm.B : ℝ)| ^ i *
    ‖defectPart (G.binMain H (ν := ν) prm j Z new t) prm.c.N i‖ ≤ 1 / 2) :
    G.binProp H (ν := ν) prm.B j Z new t = G.letterSum H (ν := ν) prm j Z new t *
      truncProp (G.binMain H (ν := ν) prm j Z new t) prm.c.N (1 / prm.B) := by
  have h1 := (G.terms_binFam H prm.B j Z new t).hasSum_bin prm.c (binFam_strength_nonneg H prm.B t) prm.kS
    (H.support t.1) (H.hermitian t.1) hν ha (τ := 1 / prm.B) hτ
  have h2 := (GateSums.summable_words norm_one_matrix_le (fun _ => le_rfl)
    (G.summable_wordNorms H hν prm ha hτ)).of_norm.hasSum
  exact h1.unique (h2.mul_right _)

include hν in
/-- **Near and far words.** The propagator of the letters is the propagator of the near letters plus the far part, if
the near letters of the bin step are those of the old family. -/
theorem letterSum_eq (ha : 0 < prm.a)
    (hτ : ∀ new : Bool, ∑ i ∈ range (2 * prm.c.N + 1), |(1 / prm.B : ℝ)| ^ i *
      ‖defectPart (G.binMain H (ν := ν) prm j Z new t) prm.c.N i‖ ≤ 1 / 2)
    (hnear : ∀ x, ¬ G.IsFar prm x →
      G.binLetter H (ν := ν) prm j Z new t x = G.binLetter H (ν := ν) prm j Z false t x) :
    G.letterSum H (ν := ν) prm j Z new t = G.nearProp H (ν := ν) prm j Z t + G.farSum H (ν := ν) prm j Z new t := by
  have hc : ∀ w : List (Leg.GLetter (Finset (Site L))),
      |if ∀ x ∈ w, ¬ G.IsFar prm x then IntervalDyson.coef Leg.glDeg (1 / prm.B) w else 0| ≤
        |IntervalDyson.coef Leg.glDeg (1 / prm.B) w| := fun w => by
    split_ifs
    · exact le_rfl
    · rw [abs_zero]; exact abs_nonneg _
  have h1 := (GateSums.summable_words norm_one_matrix_le hc (G.summable_wordNorms H hν prm ha (hτ false))).of_norm
  have h2 := (GateSums.summable_words norm_one_matrix_le (G.abs_farCoef_le prm)
    (G.summable_wordNorms H hν prm ha (hτ new))).of_norm
  have h3 := h1.hasSum.add h2.hasSum
  have h4 : HasSum (fun w : List (Leg.GLetter (Finset (Site L))) =>
      IntervalDyson.coef Leg.glDeg (1 / prm.B) w • (w.map (G.binLetter H (ν := ν) prm j Z new t)).prod) _ :=
    h3.congr_fun fun w => ?_
  · exact h4.tsum_eq
  · by_cases hw : ∀ x ∈ w, ¬ G.IsFar prm x
    · have e : ¬ ∃ x ∈ w, G.IsFar prm x := by push_neg; exact hw
      rw [if_pos hw, farCoef, if_neg e, zero_smul, add_zero]
      congr 2
      exact List.map_congr_left fun x hx => hnear x (hw x hx)
    · have e : ∃ x ∈ w, G.IsFar prm x := by push_neg at hw; exact hw
      rw [if_neg hw, farCoef, if_pos e, zero_smul, zero_add]

end Bin

end Scales

end GibbsDepth
