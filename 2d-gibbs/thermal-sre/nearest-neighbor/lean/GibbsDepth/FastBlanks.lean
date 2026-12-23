import GibbsDepth.FastInputs
import GibbsDepth.WeightConcentration

/-!
# Work space for the physical list of a branch

Blank sites (Lemma 46) for a list of weak gates that is conjugated by unitary gates of a large range. The
conjugated gates have supports of `ℓ ^ O(p)` sites, but their sizes are only `e^{-c ℓ log ℓ}`, so
`exists_weight_concentration` does not apply. In the regime of `FastUpdates.lean` all gates near a square of
side `O(N)` have a small total size, even after a multiplication by `e^{s n}` with the number `n` of sites of
the support and with `s` of order `log ℓ / N`. So one weight `e^{s M}` for all gates is enough, where `M`
counts the wrong letters, as in Eqs. (574)–(577) of the paper.

* `vnorm_heavy_physical`: at most `t` wrong letters in a set `Q`, up to an error `e^{2 - s t}`.
* `exists_workSpace_physical`: blank squares, the hypothesis `WorkSpace` of the local updates.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
open LocalUpdates WeightConcentration

/-- Operators away from `J` keep the letters at the sites of `J`. -/
theorem RightOn.mulVec {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {w : Word V q} {J B : Finset V}
    {ψ : Word V q → ℂ} {R : Op V q} (h : RightOn w J ψ) (hR : SupportedOn B R) (hd : Disjoint B J) :
    RightOn w J (R *ᵥ ψ) := fun v hv y hy => by
  obtain ⟨u, -, hu⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ u, R v u * ψ u ≠ 0 from hv)
  have h1 : AgreeOff B v u := by
    by_contra h1
    exact hu (by rw [hR.zero v u h1, zero_mul])
  rw [h1 y (Finset.disjoint_right.mp hd hy)]
  exact h u (right_ne_zero_of_mul hu) y hy

namespace FastBlanks
variable {L q : ℕ} [NeZero L] {ls : List (List (Gate (Site L) q))} {us m : List (Gate (Site L) q)} {R R' : ℕ}
  {s δ t : ℝ} {Q : Finset (Site L)}

/-- **Few wrong letters.** The list `ls` contains layers of disjoint weak gates of total diameter `R`, and
`us` is a list of unitary gates of range `R'`. Suppose that the sizes of the conjugated gates, multiplied by
`e^{s n}` with the number `n` of sites of the support, are at most `δ`, and that the gates near `Q` are few.
In the unit vector of every sublist, conjugated by `us`, the component with more than `t` wrong letters in
`Q` has norm at most `e^{2 - s t}`. -/
theorem vnorm_heavy_physical (w : Word (Site L) q) (hdis : ∀ l ∈ ls, DisjointLayer l)
    (hls : TotalDiamLE Gate.supp ls R) (hus : ∀ g ∈ us, g.IsUnitary) (hcone : ∀ Z, cone us Z ⊆ nbhd Z R')
    (hm : m.Sublist ls.flatten) (hs : 0 ≤ s) (hδ0 : 0 ≤ δ)
    (hδ : ∀ g ∈ ls.flatten, Real.exp (s * #(cone us g.supp)) * g.size ≤ δ)
    (hcount : ((ls.length * #(nbhd Q (R' + R)) : ℕ) : ℝ) * δ ≤ 1) :
    vnorm (heavyProj w Q t *ᵥ gateVec w (m.map (Gate.conj us))) ≤ Real.exp (2 - s * t) := by
  -- the gates near `Q`, and the others, which act first
  obtain ⟨far, hfs, hfd, -, e⟩ := gprod_eq_hit_reverse_mul m (nbhd Q R')
  set near := (hit m.reverse (nbhd Q R')).reverse with hnear
  have hcm : cone m.reverse (nbhd Q R') ⊆ nbhd Q (R' + R) := by
    rw [← nbhd_nbhd]
    exact (cone_sublist hm.reverse).trans (hls.cone_reverse_subset _)
  have hn1 : near.Sublist (ls.flatten.filter fun g => decide (¬ Disjoint g.supp (nbhd Q (R' + R)))) := by
    have h1 := (hit_sublist_filter hcm).reverse
    rw [← List.filter_reverse, List.reverse_reverse] at h1
    exact h1.trans (hm.filter _)
  have hn2 : near.length ≤ ls.length * #(nbhd Q (R' + R)) :=
    hn1.length_le.trans (LengthSteps.length_filter_meet_le hdis _)
  have hn3 : ∀ g ∈ near, g ∈ ls.flatten := fun g hg => (List.mem_filter.mp (hn1.subset hg)).1
  -- the weighted sizes
  have hsum : ((near.map (Gate.conj us)).map fun g => Real.exp (s * #g.supp) * g.size).sum ≤ 1 := by
    have h1 := List.sum_le_card_nsmul
      ((near.map (Gate.conj us)).map fun g => Real.exp (s * #g.supp) * g.size) δ fun x hx => by
        obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hx
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
        rw [Gate.size_conj_of_isUnitary hus]
        exact hδ g (hn3 g hg)
    rw [List.length_map, List.length_map, nsmul_eq_mul] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast hn2) hδ0).trans hcount)
  have hsum' : ((near.map (Gate.conj us)).map Gate.size).sum ≤ 1 := by
    refine (List.sum_le_sum fun g _ => ?_).trans hsum
    exact le_mul_of_one_le_left g.size_nonneg (Real.one_le_exp (mul_nonneg hs (Nat.cast_nonneg _)))
  -- the vector before the gates near `Q`
  set A := gprod (near.map (Gate.conj us)) with hA
  set u : Word (Site L) q → ℂ := gprod (far.map (Gate.conj us)) *ᵥ Pi.single w 1 with hu
  have hright : RightOn w Q u := by
    have h1 : RightOn w Q (Pi.single w 1 : Word (Site L) q → ℂ) := fun v hv y _ => by
      have h2 : v = w := by
        by_contra h2
        exact hv (Pi.single_eq_of_ne h2 _)
      rw [h2]
    refine h1.mulVec (supportedOn_gprod (Z := suppUnion Gate.supp (far.map (Gate.conj us)))
      fun g hg => subset_suppUnion hg) (disjoint_suppUnion_left.mpr fun g' hg' => ?_)
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
    exact disjoint_of_subset_left (hcone _) (disjoint_nbhd_comm.mpr (hfd g hg))
  have hzero : heavyProj w Q 0 *ᵥ u = 0 := by
    funext v
    rw [heavyProj, mulVec_diagonal, Pi.zero_apply]
    by_cases hv : u v = 0
    · rw [hv, mul_zero]
    · rw [if_neg, zero_mul]
      rw [wrongCount_eq_zero fun y hy => hright v hv y hy]
      simp
  -- one step with the weight `e^{s M}`
  have hstep := vnorm_heavy_step (w := w) (Q := Q) (A := A) (Ai := ginv (near.map (Gate.conj us))) (u := u)
    (a := 0) (b := t) (D := 1) (ε := 0) hs (ginv_mul_gprod _)
    ((norm_gprod_le_exp fun g _ => g.costLE_size).trans (Real.exp_le_exp.mpr hsum'))
    ((norm_ginv_le_exp fun g _ => g.costLE_size).trans (Real.exp_le_exp.mpr hsum'))
    ((norm_expWeight_gprod_le w Q hs _).trans (Real.exp_le_exp.mpr hsum)) le_rfl
    (by rw [hzero, vnorm_zero, zero_mul])
  have hprod : gprod (m.map (Gate.conj us)) *ᵥ (Pi.single w 1 : Word (Site L) q → ℂ) = A *ᵥ u := by
    rw [hu, hA, mulVec_mulVec, gprod_map_conj, gprod_map_conj, gprod_map_conj, e]
    simp only [Matrix.mul_assoc, gprod_mul_ginv_mul]
  have hne : 0 < vnorm (A *ᵥ u) := by
    refine lt_of_le_of_ne (vnorm_nonneg _) fun h => ?_
    rw [← hprod] at h
    exact gprod_mulVec_single_ne_zero w _ (vnorm_eq_zero.mp h.symm)
  rw [gateVec, hprod, normalize, mulVec_smul, vnorm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hne.le, inv_mul_le_iff₀ hne]
  rw [zero_add, add_zero] at hstep
  refine hstep.trans_eq ?_
  rw [sub_eq_add_neg, Real.exp_add]
  ring_nf

/-- **Blank squares for the physical list.** There are constants `α`, `κ > 0` such that in a square of side
`n` beside the data any number `T ≤ κ n²` of sites can be made blank, at depth `Cw n`, up to the error
`e^{2 - s α n²}`. The conditions on the gates are those of `vnorm_heavy_physical`, for all squares of side
`n`. -/
theorem exists_workSpace_physical : ∃ α κ : ℝ, 0 < α ∧ 0 < κ ∧ ∀ (q : ℕ) [NeZero q], ∃ Cw : ℕ,
    ∀ {L n Xd Xw T R R' : ℕ} [NeZero L] {s δ : ℝ} {ls : List (List (Gate (Site L) q))}
      {us m : List (Gate (Site L) q)} (w : Word (Site L) q), n + 2 * Xd + 1 ≤ L → Xd + 2 * n ≤ Xw →
      (T : ℝ) ≤ κ * (n : ℝ) ^ 2 → T ≤ n ^ 2 → (∀ l ∈ ls, DisjointLayer l) → TotalDiamLE Gate.supp ls R →
      (∀ g ∈ us, g.IsUnitary) → (∀ Z, cone us Z ⊆ nbhd Z R') → m.Sublist ls.flatten → 0 ≤ s → 0 ≤ δ →
      (∀ g ∈ ls.flatten, Real.exp (s * #(cone us g.supp)) * g.size ≤ δ) →
      ((ls.length * (n + 2 * (R' + R)) ^ 2 : ℕ) : ℝ) * δ ≤ 1 →
      WorkSpace w Xd Xw T (Cw * n) (Real.exp (2 - s * (α * (n : ℝ) ^ 2))) (m.map (Gate.conj us)) := by
  obtain ⟨α, κ, hα, hκ, h⟩ := exists_blank_circuit_of_weight
  refine ⟨α, κ, hα, hκ, fun q _ => ?_⟩
  obtain ⟨Cw, h⟩ := h q
  refine ⟨Cw, ?_⟩
  intro L n Xd Xw T R R' _ s δ ls us m w hL hXw hT hTn hdis hls hus hcone hm hs hδ0 hδ hcount
  refine workSpace_of_blank_circuits hL hXw hT hTn fun a b A hA hAc => ?_
  obtain ⟨U, hU, h1⟩ := h L a b n (by omega) A hA hAc w
  refine ⟨U, hU, (h1 _).trans (vnorm_heavy_physical w hdis hls hus hcone hm hs hδ0 hδ
    ((mul_le_mul_of_nonneg_right ?_ hδ0).trans hcount))⟩
  have h2 := card_nearSet_box_le a b n (R' + R)
  rw [nearSet_site_eq_nbhd] at h2
  exact_mod_cast Nat.mul_le_mul_left _ h2

end FastBlanks

end GibbsDepth
