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
