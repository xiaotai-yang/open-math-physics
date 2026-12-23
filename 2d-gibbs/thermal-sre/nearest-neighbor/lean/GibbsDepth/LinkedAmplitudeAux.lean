import GibbsDepth.LinkedCut
import GibbsDepth.LineLists
import GibbsDepth.RegularAmplitude

/-!
# Quiet evolutions for the terms across the edges of a band

Proposition 10 needs two estimates for the terms `Y` across the edges of the narrow band, see
`LinkedCut.Estimates`. The similarities by the ratios of the cuts hardly move the evolution of `Y`
(`EvoQuiet`, Eq. (247)). Moreover this evolution is close to Hermitian operators that miss the ratio at the
central cut, and the similarity hardly moves the further evolution of these operators (`EvoLocal`, the input
of Lemma 18). This file derives both estimates from Lemma 17 in `LineLocality.lean`.

* `CoreHam.restricted_quiet`: the operator `Y` evolves for a time `s` with the terms in a region `E` that
  misses the gates, and then for a time `t` with all terms. The similarity by the gates hardly changes the
  result. The region `E` has to contain what matters for the evolution of `Y` up to the time `2 T`, and the
  costs of the gates are counted from a set `S₁ ⊇ E`. The proof uses `CoreHam.line_locality` for the start
  `S₁`, and the unitarity of the evolutions for the part near `E`.
* `CoreHam.evoQuiet`, `CoreHam.evoLocal`: the two estimates. The error is `‖Y‖ e^{-c l₀ log l₀}` with
  `c = quietRate r₀`, half of the rate `lineRate r₀` in Lemma 17. If no term of the Hamiltonian acts on both
  sides of the cut (`CoreHam.Sided`), then the approximating operators for an outside term miss the inside as
  well.
* `CoreHam.QuietData`: the hypotheses for one term. In `QuietData.ofStart` the costs are counted from the
  start `S₀`, by `LinkedAmplitude.coneCost_near_start`. `QuietData.ofOrdinary` is for a start far from the
  large terms. `QuietData.ofTameList` and `QuietData.ofTame` use the results on the costs of tame lists in
  `LineLists.lean`.
* `CoreHam.ofAtoms`: a sum of operators of a schedule as a Hamiltonian with ordinary and large terms.
* `LinkedCut.withExterior`: the exterior amplitude does not enter the estimates of Proposition 10. This is
  used for several cuts at once.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

/-! ### Costs of lists of gates near a line -/

namespace LinkedAmplitude

/-- The gates of a sublist in a smaller cone cost less. -/
theorem sum_hit_le {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {N N' : List (Gate V q)}
    (hN : N'.Sublist N) {Z Z' : Finset V} (hZ : Z ⊆ Z') {c : Gate V q → ℝ} (hc : ∀ g ∈ N, 0 ≤ c g) :
    ((hit N' Z).map c).sum ≤ ((hit N Z').map c).sum := by
  refine List.Sublist.sum_le_sum ((hit_sublist_hit hN hZ).map c) fun x hx => ?_
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
  exact hc g (mem_of_mem_hit hg)

section Cost
variable {L q : ℕ} [NeZero L] {Ω : ℕ → Finset (Site L)} {W : Finset (Site L)} {N N' : List (Gate (Site L) q)}
  {c : Gate (Site L) q → ℝ} {κ : ℝ} {l₀ l₁ : ℕ}

theorem coneCost_nonneg [NeZero q] (h : ConeCost Ω W N c κ l₀ l₁) : ∀ g ∈ N, 0 ≤ c g := fun g hg => by
  haveI : Nonempty (Word (Site L) q) := ⟨fun _ => 0⟩
  exact (h.gate g hg).nonneg

/-- The conditions on the costs pass to sublists. -/
theorem coneCost_sublist [NeZero q] (h : ConeCost Ω W N c κ l₀ l₁) (hN : N'.Sublist N) :
    ConeCost Ω W N' c κ l₀ l₁ where
  le := h.le
  gate g hg := h.gate g (hN.subset hg)
  near l h1 h2 := (sum_hit_le hN Subset.rfl (coneCost_nonneg h)).trans (h.near l h1 h2)
  far := by
    rcases h.far with h1 | h1 | ⟨n, h1, h2, h3⟩
    · refine Or.inl (le_trans (List.Sublist.sum_le_sum (hN.map c) fun x hx => ?_) h1)
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
      exact coneCost_nonneg h g hg
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr ⟨n, h1, h2, fun X =>
        (sum_hit_le hN Subset.rfl (coneCost_nonneg h)).trans (h3 X)⟩)

end Cost

/-! #### The start of the costs -/

section Start
variable {L q r₀ : ℕ} [NeZero L] {b : ℝ} {B : Type*} [Fintype B] (P : CoreHam L q r₀ b B)
  {S₀ W : Finset (Site L)} {κ : ℝ} {l₀ l₁ : ℕ} {N : List (Gate (Site L) q)} {c : Gate (Site L) q → ℝ}

theorem near_near (S₀ : Finset (Site L)) (l l' : ℕ) : P.near (P.near S₀ l) l' = P.near S₀ (l + l') := by
  rw [CoreHam.near, CoreHam.near, LineLists.thicken_union, LineLists.thicken_thicken,
    LineLists.thicken_thicken, union_assoc, CoreHam.near]
  congr 1
  exact union_eq_left.mpr (thicken_mono Subset.rfl (by omega))

/-- A finer tiling has more cells. -/
theorem card_cellsMeeting_le_mul {n M : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M) (X : Finset (Site L)) :
    #(cellsMeeting L n X) ≤ #(cellsMeeting L (n * M) X) := by
  have hnM : 1 ≤ n * M := Nat.mul_pos hn hM
  haveI : NeZero (n * M) := ⟨by omega⟩
  -- a point of `X` in every cell
  have h : ∀ i ∈ cellsMeeting L n X, ∃ j ∈ cellsMeeting L (n * M) X,
      ((j.1 : ℕ) / M, (j.2 : ℕ) / M) = ((i.1 : ℕ), (i.2 : ℕ)) := fun i hi => by
    obtain ⟨x, hx, hxX⟩ := not_disjoint_iff.mp ((mem_filter_univ i).mp hi)
    refine ⟨(⟨arcIdx (n * M) x.1, arcIdx_lt hnM x.1⟩, ⟨arcIdx (n * M) x.2, arcIdx_lt hnM x.2⟩),
      (mem_filter_univ _).mpr (not_disjoint_iff.mpr ⟨x, mem_tile_self (n * M) x, hxX⟩), ?_⟩
    have h1 : tileIdx n x = ((i.1 : ℕ), (i.2 : ℕ)) := mem_tile.mp hx
    rw [← h1]
    exact Prod.ext (arcIdx_mul_div hM n x.1) (arcIdx_mul_div hM n x.2)
  choose! f hf hfc using h
  refine card_le_card_of_injOn f hf fun i hi j hj hij => ?_
  have h1 := (hfc i hi).symm.trans ((congrArg (fun k : Fin (n * M) × Fin (n * M) =>
    ((k.1 : ℕ) / M, (k.2 : ℕ) / M)) hij).trans (hfc j hj))
  exact Prod.ext (Fin.ext (congrArg Prod.fst h1)) (Fin.ext (congrArg Prod.snd h1))

theorem cellsMeeting_mono {n : ℕ} {X X' : Finset (Site L)} (h : X ⊆ X') :
    cellsMeeting L n X ⊆ cellsMeeting L n X' := fun i hi =>
  (mem_filter_univ i).mpr fun h1 => (mem_filter_univ i).mp hi (disjoint_of_subset_right h h1)

/-- **The start of the costs.** If the costs of the gates are bounded in the neighborhoods of `S₀`, they are
also bounded in the neighborhoods of the larger set `P.near S₀ l₀`, with a larger constant. This gives the
hypothesis of `CoreHam.restricted_quiet` for every region `E ⊆ P.near S₀ l₀`. -/
theorem coneCost_near_start (h : ConeCost (P.near S₀) W N c κ l₀ l₁) (hκ : 0 ≤ κ) (hl₀ : 32 ≤ l₀)
    (hl₁ : 4 * l₀ ≤ l₁) : ∃ l₁', ConeCost (P.near (P.near S₀ l₀)) W N c (4 * κ) l₀ l₁' := by
  -- the condition for the radii
  have near : ∀ l₁', l₀ + l₁' ≤ l₁ → ∀ l, l₀ ≤ l → l ≤ l₁' →
      ((hit N (P.near (P.near S₀ l₀) l)).map c).sum ≤ 4 * κ * l := fun l₁' h1 l h2 h3 => by
    rw [near_near]
    refine (h.near (l₀ + l) (by omega) (by omega)).trans ?_
    have h4 : (l₀ : ℝ) ≤ l := by exact_mod_cast h2
    have h5 : κ * l₀ ≤ κ * l := mul_le_mul_of_nonneg_left h4 hκ
    have h6 : 0 ≤ κ * l := by positivity
    push_cast
    linarith
  rcases h.far with h1 | h1 | ⟨n, h1, h2, h3⟩
  · refine ⟨l₁ - l₀, ⟨by omega, h.gate, near _ (by omega), Or.inl (h1.trans ?_)⟩⟩
    have h2 : (l₁ : ℝ) ≤ 4 * (l₁ - l₀ : ℕ) := by exact_mod_cast (by omega : l₁ ≤ 4 * (l₁ - l₀))
    calc κ * l₁ ≤ κ * (4 * (l₁ - l₀ : ℕ)) := mul_le_mul_of_nonneg_left h2 hκ
      _ = _ := by ring
  · refine ⟨l₁ - l₀, ⟨by omega, h.gate, near _ (by omega), Or.inr (Or.inl ?_)⟩⟩
    rwa [near_near, show l₀ + (l₁ - l₀) = l₁ by omega]
  · -- a tiling with half the side
    have hn : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; simp at h1; omega
      · exact h0
    have hρ : L / (n * 2) = L / n / 2 := (Nat.div_div_eq_div_mul L n 2).symm
    set ρ := L / n
    refine ⟨min (l₁ / 2) (64 * (ρ / 2)), ⟨by omega, h.gate, near _ (by omega),
      Or.inr (Or.inr ⟨n * 2, ?_, ?_, fun X => (h3 X).trans ?_⟩)⟩⟩
    · rw [hρ]; omega
    · rw [hρ]; omega
    · rw [hρ, near_near]
      have h4 : #(cellsMeeting L n (X \ P.near S₀ (l₁ / 2))) ≤
          #(cellsMeeting L (n * 2) (X \ P.near S₀ (l₀ + min (l₁ / 2) (64 * (ρ / 2)) / 2))) :=
        (card_le_card (cellsMeeting_mono (sdiff_subset_sdiff Subset.rfl (P.near_mono (by omega))))).trans
          (card_cellsMeeting_le_mul hn one_le_two _)
      have h5 : (l₁ : ℝ) ≤ 4 * (min (l₁ / 2) (64 * (ρ / 2)) : ℕ) := by
        exact_mod_cast (by omega : l₁ ≤ 4 * min (l₁ / 2) (64 * (ρ / 2)))
      have h6 : (ρ : ℝ) ≤ 4 * (ρ / 2 : ℕ) := by exact_mod_cast (by omega : ρ ≤ 4 * (ρ / 2))
      have h7 := Nat.cast_le (α := ℝ).mpr h4
      calc κ * l₁ + κ * ρ * #(cellsMeeting L n (X \ P.near S₀ (l₁ / 2)))
          ≤ κ * (4 * (min (l₁ / 2) (64 * (ρ / 2)) : ℕ)) + κ * (4 * (ρ / 2 : ℕ)) *
            #(cellsMeeting L (n * 2) (X \ P.near S₀ (l₀ + min (l₁ / 2) (64 * (ρ / 2)) / 2))) := by gcongr
        _ = _ := by ring

end Start

end LinkedAmplitude

/-! ### A restricted evolution followed by the full evolution -/

/-- The rate in the bounds for the crossing terms. It depends only on the range. -/
def quietRate (r₀ : ℕ) : ℝ := lineRate r₀ / 2

theorem quietRate_pos (r₀ : ℕ) : 0 < quietRate r₀ := half_pos (lineRate_pos r₀)

/-- The scalars of `CoreHam.restricted_quiet`. -/
theorem LinkedAmplitude.quiet_scalar {r₀ l₀ v : ℕ} {b T κ : ℝ} (hs : LineScale (lineConst r₀) b T κ l₀ v) :
    10 * Real.exp (-(lineRate r₀ * l₀ * Real.log l₀)) * Real.exp (2 * (κ * l₀)) ≤
      Real.exp (-(quietRate r₀ * l₀ * Real.log l₀)) := by
  have hrate := hs.rate_ge
  have hκ := hs.cost_nonneg
  have hr := LineLocality.one_le_range r₀
  have hl : (1 : ℝ) ≤ l₀ := by exact_mod_cast hs.size_pos
  set u := Real.log l₀ / ((r₀ : ℝ) + 1) with hu
  have e1 : lineRate r₀ * l₀ * Real.log l₀ = l₀ * u / 64 := by rw [lineRate, hu]; field_simp
  have e2 : quietRate r₀ * l₀ * Real.log l₀ = l₀ * u / 128 := by
    rw [quietRate, div_mul_eq_mul_div, div_mul_eq_mul_div, e1]; ring
  have h1 : 200000 * (1 + κ) * l₀ ≤ l₀ * u := by
    rw [mul_comm (l₀ : ℝ)]; exact mul_le_mul_of_nonneg_right hrate (by linarith)
  have h2 : 0 ≤ κ * l₀ := by positivity
  have h3 : (10 : ℝ) ≤ Real.exp 9 := by linarith [Real.add_one_le_exp (9 : ℝ)]
  rw [e1, e2]
  calc _ ≤ Real.exp 9 * Real.exp (-(l₀ * u / 64)) * Real.exp (2 * (κ * l₀)) := by gcongr
    _ = Real.exp (9 + -(l₀ * u / 64) + 2 * (κ * l₀)) := by rw [Real.exp_add, Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

namespace CoreHam
variable {L q r₀ : ℕ} [NeZero L] {b : ℝ} {B : Type*} [Fintype B] (P : CoreHam L q r₀ b B)
  {S S₀ S₁ W E M : Finset (Site L)} {Y : Op (Site L) q} {s t T κ : ℝ} {l₀ l₁ : ℕ}
  {N N' : List (Gate (Site L) q)} {c : Gate (Site L) q → ℝ}

/-- **A restricted evolution followed by the full evolution.** Let `Y` be supported on `S₀`, and let the
region `E` contain what matters for the evolution of `Y` up to the time `2 T`, in the sense of `IsCut`. All
gates of `N` miss `E`, and their costs are counted from a set `S₁ ⊇ E`. Then the similarity by `N` hardly
changes the operator that arises if `Y` first evolves with the terms in `E` for a time `s` and then with all
terms for a time `t`. For `s = 0` this is Eq. (247), `line_locality_self`. -/
theorem restricted_quiet (hW : ∀ Z ∈ P.F, P.H.term Z ≠ 0 → Z ⊆ W)
    (hs : LineScale (lineConst r₀) b (2 * T) κ l₀ #W) (hE : P.IsCut (lineConst r₀) (2 * T) S₀ l₀ E)
    (hES : E ⊆ S₁) (hN : ConeCost (P.near S₁) W N c κ l₀ l₁) (hNE : ∀ g ∈ N, Disjoint g.supp E)
    (hY : SupportedOn S₀ Y) (hsT : |s| ≤ T) (htT : |t| ≤ T) :
    ‖ginv N * evo P.total t (evo (P.ham E) s Y) * gprod N - evo P.total t (evo (P.ham E) s Y)‖ ≤
      ‖Y‖ * Real.exp (-(quietRate r₀ * l₀ * Real.log l₀)) := by
  have hT : 0 ≤ T := (abs_nonneg s).trans hsT
  have hSE := hE.start_subset
  set δ := Real.exp (-(lineRate r₀ * l₀ * Real.log l₀)) with hδ
  have hδ0 : 0 < δ := Real.exp_pos _
  set Z := evo (P.ham E) s Y with hZ
  have hZE : SupportedOn E Z := WeightedEvolution.supportedOn_evo (P.supportedOn_ham E) (hY.mono hSE) s
  have hZn : ‖Z‖ = ‖Y‖ := norm_evo (P.ham_isHermitian E) s Y
  set Ω := P.near S₁ l₀ with hΩ
  have hSΩ : S₁ ⊆ Ω := P.subset_near S₁ l₀
  -- the restriction to a neighborhood of `S₁`, after the similarity and in norm
  have h1 : ‖ginv N * (evo P.total t Z - evo (P.ham Ω) t Z) * gprod N‖ ≤ ‖Y‖ * δ := by
    have h := P.line_locality hW hs hN (P.isCut_near (lineConst r₀) (2 * T) S₁ l₀)
      (P.near_mono (le_min (by omega) hN.le)) isHermitian_zero (supportedOn_zero _) (hZE.mono hES)
      (htT.trans (by linarith))
    rwa [add_zero, add_zero, hZn] at h
  have h2 : ‖evo P.total t Z - evo (P.ham Ω) t Z‖ ≤ ‖Y‖ * δ := by
    have h := P.norm_evo_total_sub_le hW hs (P.isCut_near (lineConst r₀) (2 * T) S₁ l₀) isHermitian_zero
      (supportedOn_zero _) (hZE.mono hES) (htT.trans (by linarith))
    rwa [add_zero, add_zero, hZn] at h
  -- the restrictions of the evolution of `Y`
  have h3 : ∀ Ω', P.IsCut (lineConst r₀) (2 * T) S₀ l₀ Ω' → ∀ r, |r| ≤ 2 * T →
      ‖evo P.total r Y - evo (P.ham Ω') r Y‖ ≤ ‖Y‖ * δ := fun Ω' h r hr => by
    have h := P.norm_evo_total_sub_le hW hs h isHermitian_zero (supportedOn_zero _) hY hr
    rwa [add_zero, add_zero] at h
  have hΩc : P.IsCut (lineConst r₀) (2 * T) S₀ l₀ Ω := (P.isCut_near (lineConst r₀) (2 * T) S₀ l₀).mono
    (union_subset_union (thicken_mono (hSE.trans hES) le_rfl) Subset.rfl)
  have key : ∀ r, |r| ≤ 2 * T → ‖evo (P.ham Ω) r Y - evo (P.ham E) r Y‖ ≤ 2 * (‖Y‖ * δ) := fun r hr => by
    have e : evo (P.ham Ω) r Y - evo (P.ham E) r Y =
        (evo P.total r Y - evo (P.ham E) r Y) - (evo P.total r Y - evo (P.ham Ω) r Y) := by abel
    rw [e]
    exact (norm_sub_le _ _).trans ((add_le_add (h3 E hE r hr) (h3 Ω hΩc r hr)).trans_eq (by ring))
  -- the part near `E` is small in norm, since the evolutions are unitary
  set D := evo (P.ham Ω) t Z - evo (P.ham E) t Z with hD
  have h4 : ‖D‖ ≤ 4 * (‖Y‖ * δ) := by
    have e : D = (evo (P.ham Ω) (t + s) Y - evo (P.ham E) (t + s) Y) -
        evo (P.ham Ω) t (evo (P.ham Ω) s Y - evo (P.ham E) s Y) := by
      rw [hD, hZ, evo_sub, evo_evo, evo_evo]; abel
    have h5 : |t + s| ≤ 2 * T := (abs_add_le t s).trans (by linarith)
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_evo (P.ham_isHermitian Ω)]
    linarith [key (t + s) h5, key s (hsT.trans (by linarith))]
  have hZE' : SupportedOn E (evo (P.ham E) t Z) :=
    WeightedEvolution.supportedOn_evo (P.supportedOn_ham E) hZE t
  have hDΩ : SupportedOn Ω D := (WeightedEvolution.supportedOn_evo (P.supportedOn_ham Ω)
    (hZE.mono (hES.trans hSΩ)) t).sub (hZE'.mono (hES.trans hSΩ))
  have h5 : ‖ginv N * D * gprod N‖ ≤ 4 * (‖Y‖ * δ) * Real.exp (2 * (κ * l₀)) :=
    (hN.similarityCost.bound_le hDΩ (hN.near l₀ le_rfl hN.le)).trans
      (mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le)
  have h6 : ginv N * evo (P.ham E) t Z * gprod N = evo (P.ham E) t Z := conj_eq_self_of_disjoint hZE' hNE
  -- the sum
  have e : ginv N * evo P.total t Z * gprod N - evo P.total t Z =
      ginv N * (evo P.total t Z - evo (P.ham Ω) t Z) * gprod N + ginv N * D * gprod N -
        (evo P.total t Z - evo (P.ham Ω) t Z) - D := by
    have h7 : ginv N * evo P.total t Z * gprod N =
        ginv N * (evo P.total t Z - evo (P.ham Ω) t Z) * gprod N + ginv N * D * gprod N +
          ginv N * evo (P.ham E) t Z * gprod N := by
      rw [hD]; simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [h7, h6, hD]; abel
  have h7 : 1 ≤ Real.exp (2 * (κ * l₀)) :=
    Real.one_le_exp (mul_nonneg zero_le_two (mul_nonneg hs.cost_nonneg (Nat.cast_nonneg _)))
  have h8 : 0 ≤ ‖Y‖ * δ := by positivity
  rw [e]
  calc _ ≤ ‖Y‖ * δ + 4 * (‖Y‖ * δ) * Real.exp (2 * (κ * l₀)) + ‖Y‖ * δ + 4 * (‖Y‖ * δ) :=
        (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
          (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h5)) h2)) h4)
    _ ≤ ‖Y‖ * (10 * δ * Real.exp (2 * (κ * l₀))) := by nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (LinkedAmplitude.quiet_scalar hs) (norm_nonneg _)

/-! ### The two estimates for a crossing term -/

/-- No term of the Hamiltonian acts on both sides of the region `M`. -/
def Sided (M : Finset (Site L)) : Prop :=
  (∀ Z ∈ P.F, P.H.term Z ≠ 0 → Z ⊆ M ∨ Disjoint Z M) ∧
    ∀ i, P.big i ≠ 0 → P.core i ⊆ M ∨ Disjoint (P.core i) M

variable {P} in
/-- If no term acts on both sides of `M`, an operator off `M` stays off `M`. -/
theorem Sided.supportedOn_evo (h : P.Sided M) (hY : SupportedOn Mᶜ Y) (E : Finset (Site L)) (s : ℝ) :
    SupportedOn Mᶜ (evo (P.ham E) s Y) := by
  classical
  have hop : ∀ a ∈ P.idx E, P.op a ≠ 0 → P.dom a ⊆ M ∨ Disjoint (P.dom a) M := fun a ha h0 => by
    cases a with
    | inl Z => exact h.1 Z (P.inl_mem_idx.mp ha).1 h0
    | inr i => exact h.2 i h0
  set H₁ := ∑ a ∈ P.idx E with Disjoint (P.dom a) M, P.op a with hH₁
  set H₂ := ∑ a ∈ P.idx E with ¬ Disjoint (P.dom a) M, P.op a with hH₂
  have h1 : SupportedOn Mᶜ H₁ := SupportedOn.sum fun a ha =>
    (P.supportedOn_op a).mono (subset_compl_iff_disjoint_right.mpr (mem_filter.mp ha).2)
  have h2 : SupportedOn M H₂ := SupportedOn.sum fun a ha => by
    obtain ⟨ha1, ha2⟩ := mem_filter.mp ha
    by_cases h0 : P.op a = 0
    · rw [h0]; exact supportedOn_zero _
    · exact (P.supportedOn_op a).mono ((hop a ha1 h0).resolve_right ha2)
  have e : P.ham E = H₁ + H₂ := by rw [ham_eq_sum, hH₁, hH₂, sum_filter_add_sum_filter_not]
  rw [e, evo_add_eq_left s (h2.commute h1 disjoint_compl_right) (h2.commute hY disjoint_compl_right)]
  exact WeightedEvolution.supportedOn_evo h1 hY s

section Estimates
variable (hW : ∀ Z ∈ P.F, P.H.term Z ≠ 0 → Z ⊆ W)
  (hs : LineScale (lineConst r₀) b (2 * T) κ l₀ #W) (hE : P.IsCut (lineConst r₀) (2 * T) S₀ l₀ E)
  (hES : E ⊆ S₁) (hN : ConeCost (P.near S₁) W N c κ l₀ l₁) (hNE : ∀ g ∈ N, Disjoint g.supp E)
  (hY : SupportedOn S₀ Y)
include hW hs hE hES hN hNE hY

/-- **Eq. (247)** for the list `N`. -/
theorem evoQuiet : EvoQuiet P.total (Gate.ofList N)
    (‖Y‖ * Real.exp (-(quietRate r₀ * l₀ * Real.log l₀))) T Y :=
  fun t ht => by
    have h := P.restricted_quiet hW hs hE hES hN hNE hY (s := 0) (by
      rw [abs_zero]; exact (abs_nonneg t).trans ht) ht
    rwa [evo_zero] at h

/-- **The input of Lemma 18.** The evolution of `Y` is close to the evolution with the terms in `E`. The
latter misses the gates of `N`. It also misses the region `M` if `Y` is off `M` and no term acts on both sides
of `M`. -/
theorem evoLocal (hYh : Y.IsHermitian) (hM : M = ∅ ∨ P.Sided M ∧ SupportedOn Mᶜ Y) :
    EvoLocal P.total (Gate.ofList N) (M ∪ (Gate.ofList N).supp)
      (‖Y‖ * Real.exp (-(quietRate r₀ * l₀ * Real.log l₀))) T Y := fun s hsT => by
  have hT : 0 ≤ T := (abs_nonneg s).trans hsT
  refine ⟨evo (P.ham E) s Y, evo_isHermitian (P.ham_isHermitian E) s hYh, ?_, ?_, fun t ht =>
    P.restricted_quiet hW hs hE hES hN hNE hY hsT ht⟩
  · have h1 : SupportedOn E (evo (P.ham E) s Y) :=
      WeightedEvolution.supportedOn_evo (P.supportedOn_ham E) (hY.mono hE.start_subset) s
    have h2 : SupportedOn Mᶜ (evo (P.ham E) s Y) := by
      rcases hM with rfl | ⟨h, hYM⟩
      · rw [compl_empty]; exact SupportedOn.univ _
      · exact h.supportedOn_evo hYM E s
    have h3 : E ⊆ (Gate.ofList N).suppᶜ := subset_compl_iff_disjoint_left.mpr
      (disjoint_suppUnion_left.mpr hNE)
    rw [compl_union]
    exact h2.inter (h1.mono h3)
  · have h := P.norm_evo_total_sub_le hW hs hE isHermitian_zero (supportedOn_zero _) hY
      (hsT.trans (by linarith : T ≤ 2 * T))
    rw [add_zero, add_zero] at h
    refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) (norm_nonneg _))
    have h1 : 0 ≤ Real.log l₀ := le_trans (by positivity) hs.log_ge
    have h2 : quietRate r₀ ≤ lineRate r₀ := half_le_self (lineRate_pos r₀).le
    gcongr

end Estimates

/-! ### The data for one term -/

/-- **The locality data for a term with support `S`**, in the Hamiltonian `P` with ordinary terms in `W` and
large terms on the cores. The gates of the list `N` should hardly change the evolution of the term up to the
time `T`. The error is `e^{-c l₀ log l₀}` with `c = quietRate r₀`. -/
structure QuietData {L q r₀ : ℕ} [NeZero L] {b : ℝ} {B : Type*} [Fintype B] (P : CoreHam L q r₀ b B)
    (W : Finset (Site L)) (N : List (Gate (Site L) q)) (T : ℝ) (S : Finset (Site L)) (l₀ : ℕ) where
  /-- The start. It contains the support of the term. It can be larger, so that all terms near one end of a
  line have the same data. -/
  S₀ : Finset (Site L)
  /-- The region of the restricted evolution. -/
  E : Finset (Site L)
  /-- The set from which the costs of the gates are counted. One can take `E`. -/
  S₁ : Finset (Site L)
  /-- The radius up to which the costs are bounded by the length. -/
  l₁ : ℕ
  /-- The cost of a gate, for instance `logCost`. -/
  cost : Gate (Site L) q → ℝ
  /-- The cost per unit length. -/
  κ : ℝ
  /-- The term is supported on the start. -/
  supp : S ⊆ S₀
  /-- The relations between the parameters. The time is `2 T`. -/
  scale : LineScale (lineConst r₀) b (2 * T) κ l₀ #W
  /-- The region `E` contains what matters for the evolution from `S₀`. It can be cut at walls. -/
  isCut : P.IsCut (lineConst r₀) (2 * T) S₀ l₀ E
  /-- The costs are counted from a set that contains the region. -/
  subset : E ⊆ S₁
  /-- The costs of the gates in the neighborhoods of `S₁` and of the cores. -/
  coneCost : ConeCost (P.near S₁) W N cost κ l₀ l₁
  /-- The gates miss the region `E`. -/
  miss : ∀ g ∈ N, Disjoint g.supp E

namespace QuietData
variable {P}

/-- The data for a sublist. -/
def sublist [NeZero q] (h : P.QuietData W N T S l₀) (hN : N'.Sublist N) : P.QuietData W N' T S l₀ :=
  { h with
    coneCost := LinkedAmplitude.coneCost_sublist h.coneCost hN
    miss := fun g hg => h.miss g (hN.subset hg) }

/-- **The costs counted from the start.** It is sufficient that the costs are bounded in the neighborhoods of
the start `S₀`, for radii up to `l₁ ≥ 4 l₀`. The constant changes by the factor `4`. -/
def ofStart (hS : S ⊆ S₀) (hκ : 0 ≤ κ) (hs : LineScale (lineConst r₀) b (2 * T) (4 * κ) l₀ #W)
    (hE : P.IsCut (lineConst r₀) (2 * T) S₀ l₀ E) (hN : ConeCost (P.near S₀) W N c κ l₀ l₁)
    (hl : 4 * l₀ ≤ l₁) (hNE : ∀ g ∈ N, Disjoint g.supp E) : P.QuietData W N T S l₀ :=
  have hl₀ : 32 ≤ l₀ := by
    have h1 := hs.size_ge
    have h2 := LineLocality.one_le_range r₀
    have h3 : (32 : ℝ) ≤ l₀ := by nlinarith
    exact_mod_cast h3
  have h := LinkedAmplitude.coneCost_near_start P hN hκ hl₀ hl
  { S₀ := S₀
    E := E ∩ P.near S₀ l₀
    S₁ := P.near S₀ l₀
    l₁ := h.choose
    cost := c
    κ := 4 * κ
    supp := hS
    scale := hs
    isCut := hE.inter
    subset := inter_subset_right
    coneCost := h.choose_spec
    miss := fun g hg => disjoint_of_subset_right inter_subset_left (hNE g hg) }

/-- **An ordinary start.** If `S₀` is far from the cores, the region is the neighborhood of `S₀`. -/
def ofOrdinary (hS : S ⊆ S₀) (hs : LineScale (lineConst r₀) b (2 * T) κ l₀ #W)
    (hfar : ∀ x ∈ S₀, ∀ y ∈ P.cores, 3 * l₀ < Site.dist x y)
    (hN : ConeCost (P.near (thicken S₀ l₀)) W N c κ l₀ l₁)
    (hNE : ∀ g ∈ N, Disjoint g.supp (thicken S₀ l₀)) : P.QuietData W N T S l₀ where
  S₀ := S₀
  E := thicken S₀ l₀
  S₁ := thicken S₀ l₀
  l₁ := l₁
  cost := c
  κ := κ
  supp := hS
  scale := hs
  isCut := P.isCut_thicken _ _ hs.range_le hfar
  subset := Subset.rfl
  coneCost := hN
  miss := hNE

/-- **A tame list of gates**, for instance near the ends of lines in the second pass. The region `E` can be
cut at walls. The small gates satisfy the few-balls condition for `E` and the cores, and there are at most
`n₁` end regions. The lengths `s` and `R` of the list are at most `a l₀`. See `TameList.coneCost`. -/
def ofTameList {J : Type*} [Fintype J] {γ : Finset (Site L)} {F : J → Finset (Site L)}
    {T₀ s R a n₀ n₁ C : ℕ} {K : ℝ} (hN : TameList γ F T₀ s N R K) (hRT : R ≤ T₀) (hS : S ⊆ S₀)
    (hE : P.IsCut (lineConst r₀) (2 * T) S₀ l₀ E)
    (hs : LineScale (lineConst r₀) b (2 * T)
      ((n₀ * (2 * C * (a + 1) + a) + (n₁ + 3) * (18 * a + 2)) * K) l₀ #W)
    (hsl : s ≤ a * l₀) (hR : R ≤ a * l₀) (hl : l₀ ≤ l₁) (h5 : 5 ≤ l₁) (hL : l₁ ≤ L)
    (hγ : FewBalls γ (E ∪ P.cores) n₀ C (l₀ + R) (l₁ + R)) (hF : #{j | (F j).Nonempty} ≤ n₁)
    (hNE : ∀ g ∈ N, Disjoint g.supp E) : P.QuietData W N T S l₀ where
  S₀ := S₀
  E := E
  S₁ := E
  l₁ := l₁
  cost := OrientedBase.logCost
  κ := (n₀ * (2 * C * (a + 1) + a) + (n₁ + 3) * (18 * a + 2)) * K
  supp := hS
  scale := hs
  isCut := hE
  subset := Subset.rfl
  coneCost := hN.coneCost hRT P W hsl hR hl h5 hL hγ hF
  miss := hNE

/-- **A single term near closed curves**, as in the first pass. There are no large terms, the support `S` has
diameter at most `l₀`, and the gates form a tame list without end regions. The `l₀`-neighborhood of the term
has to miss the gates. The lengths `s` and `R` of the list are at most `a l₀`. -/
def ofTame {J : Type*} [Fintype J] [IsEmpty J] {γ : Finset (Site L)} {F : J → Finset (Site L)} {T₀ s R a : ℕ}
    {K : ℝ} (hN : TameList γ F T₀ s N R K) (hRT : R ≤ T₀) (hP : P.cores = ∅) (hS : DiamLE S l₀)
    (hs : LineScale (lineConst r₀) b (2 * T) ((2 * (3 + 1) * (a + 1) + 55 * a + 6) * K) l₀ #W)
    (hsl : s ≤ a * l₀) (hR : R ≤ a * l₀) (h5 : 5 ≤ l₀) (hL : l₀ ≤ L)
    (hNE : ∀ g ∈ N, Disjoint g.supp (thicken S l₀)) : P.QuietData W N T S l₀ :=
  ofOrdinary (c := OrientedBase.logCost) (l₁ := l₀) Subset.rfl hs
    (fun _ _ y hy => absurd (hP ▸ hy) (notMem_empty y))
    (by
      have h := hN.coneCost_of_diamLE hRT P hP (S₀ := thicken S l₀) W (C := 3) (l₁ := l₀)
        ((hS.thicken l₀).mono (by omega)) hsl hR le_rfl h5 hL
      exact_mod_cast h) hNE

end QuietData

end CoreHam

/-! ### A Hamiltonian with large terms from the operators of a schedule -/

section Atoms
variable {L q r₀ : ℕ} [NeZero L] {b : ℝ} {ι : Type*} {σ : Schedule (Site L) ι}
  (H : Interaction L q r₀ b) (k : σ.Ops q) (A : Finset ι) (ord : ι → Prop)

open Classical in
/-- **The sum of the operators `k c`, `c ∈ A`, as a Hamiltonian with large terms.** The atoms with `ord c` are
ordinary: `k c` is the term of the interaction `H` with the support of `c`, or it is zero. The other atoms are
large terms, with their supports as cores. -/
def CoreHam.ofAtoms : CoreHam L q r₀ b (A.filter fun c => ¬ ord c ∧ k c ≠ 0) where
  H := H
  F := (A.filter fun c => ord c ∧ k c ≠ 0).image σ.S
  core c := σ.S c
  big c := k c
  herm c := k.herm c
  supp c := k.supp c

variable {H k A ord}

/-- The total Hamiltonian, if different ordinary atoms have different supports. -/
theorem CoreHam.ofAtoms_total (hk : ∀ c ∈ A, ord c → k c ≠ 0 → k c = H.term (σ.S c))
    (hS : ∀ c ∈ A, ∀ c' ∈ A, ord c → ord c' → k c ≠ 0 → k c' ≠ 0 → σ.S c = σ.S c' → c = c') :
    (CoreHam.ofAtoms H k A ord).total = ∑ c ∈ A, k c := by
  classical
  have h1 : ∑ Z ∈ (CoreHam.ofAtoms H k A ord).F, H.term Z = ∑ c ∈ A with ord c ∧ k c ≠ 0, k c := by
    change ∑ Z ∈ (A.filter fun c => ord c ∧ k c ≠ 0).image σ.S, H.term Z = _
    rw [sum_image fun c hc c' hc' h => ?_]
    · refine sum_congr (by congr) fun c hc => ?_
      obtain ⟨h1, h2, h3⟩ := mem_filter.mp hc
      exact (hk c h1 h2 h3).symm
    · obtain ⟨h1, h2, h3⟩ := mem_filter.mp hc
      obtain ⟨h1', h2', h3'⟩ := mem_filter.mp hc'
      exact hS c h1 c' h1' h2 h2' h3 h3' h
  have h2 : ∑ i, (CoreHam.ofAtoms H k A ord).big i = ∑ c ∈ A with ¬ ord c ∧ k c ≠ 0, k c := by
    change ∑ i : (A.filter fun c => ¬ ord c ∧ k c ≠ 0), k i = _
    rw [sum_coe_sort (A.filter fun c => ¬ ord c ∧ k c ≠ 0) fun c => k c]
  have h3 : ∑ c ∈ A, k c = ∑ c ∈ A with k c ≠ 0, k c := (sum_filter_ne_zero _).symm
  change ∑ Z ∈ (CoreHam.ofAtoms H k A ord).F, H.term Z + ∑ i, (CoreHam.ofAtoms H k A ord).big i = _
  rw [h1, h2, h3, ← sum_filter_add_sum_filter_not (A.filter fun c => k c ≠ 0) ord, filter_filter,
    filter_filter]
  congr 1 <;> refine sum_congr (filter_congr fun c _ => and_comm) fun _ _ => rfl

theorem CoreHam.ofAtoms_region {W : Finset (Site L)} (h : ∀ c ∈ A, k c ≠ 0 → σ.S c ⊆ W) :
    ∀ Z ∈ (CoreHam.ofAtoms H k A ord).F, (CoreHam.ofAtoms H k A ord).H.term Z ≠ 0 → Z ⊆ W := fun Z hZ _ => by
  classical
  obtain ⟨c, hc, rfl⟩ := mem_image.mp hZ
  obtain ⟨h1, -, h3⟩ := mem_filter.mp hc
  exact h c h1 h3

theorem CoreHam.ofAtoms_sided {M : Finset (Site L)}
    (h : ∀ c ∈ A, k c ≠ 0 → σ.S c ⊆ M ∨ Disjoint (σ.S c) M) : (CoreHam.ofAtoms H k A ord).Sided M := by
  classical
  constructor
  · intro Z hZ _
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hZ
    obtain ⟨h1, -, h3⟩ := mem_filter.mp hc
    exact h c h1 h3
  · intro i h0
    exact h i.1 (mem_filter.mp i.2).1 h0

/-- The cores are the supports of the large atoms. -/
theorem CoreHam.mem_cores_ofAtoms {x : Site L} :
    x ∈ (CoreHam.ofAtoms H k A ord).cores ↔ ∃ c ∈ A, ¬ ord c ∧ k c ≠ 0 ∧ x ∈ σ.S c := by
  classical
  rw [cores, mem_biUnion]
  constructor
  · rintro ⟨i, -, h⟩
    obtain ⟨h1, h2, h3⟩ := mem_filter.mp i.2
    exact ⟨i.1, h1, h2, h3, h⟩
  · rintro ⟨c, h1, h2, h3, h⟩
    exact ⟨⟨c, mem_filter.mpr ⟨h1, h2, h3⟩⟩, mem_univ _, h⟩

/-- Without large atoms there are no cores. -/
theorem CoreHam.cores_ofAtoms_eq_empty (h : ∀ c ∈ A, ord c) : (CoreHam.ofAtoms H k A ord).cores = ∅ :=
  eq_empty_of_forall_notMem fun _ hx => by
    obtain ⟨c, hc, h1, -⟩ := CoreHam.mem_cores_ofAtoms.mp hx
    exact h1 (h c hc)

end Atoms

/-! ### The exterior of a cut -/

namespace LinkedCut
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} (C : LinkedCut V q) {ε Λ Λ' T : ℝ}

/-- The same cut with another exterior amplitude `Lx` and another outside factor `Lo`. -/
def withExterior (Lo : Op V q) (Lx : TwoSided C.N C.Pᶜ q) (hLo : SupportedOn C.Nᶜ Lo)
    (h : Lo * C.M = C.U.prod * gibbsRoot (C.Kn.sum + C.Kz.sum + C.X.sum) * Lx.prod * C.E.gate.op *
      C.Gs.gate.op) : LinkedCut V q :=
  { C with
    Lo := Lo
    Lx := Lx
    supp_Lo := hLo
    factor := h }

section
variable {Lo : Op V q} {Lx : TwoSided C.N C.Pᶜ q} (hLo : SupportedOn C.Nᶜ Lo)
  (h : Lo * C.M = C.U.prod * gibbsRoot (C.Kn.sum + C.Kz.sum + C.X.sum) * Lx.prod * C.E.gate.op *
    C.Gs.gate.op)

theorem withExterior_G : (C.withExterior Lo Lx hLo h).G = C.G := rfl
theorem withExterior_K : (C.withExterior Lo Lx hLo h).K = C.K := rfl
theorem withExterior_Q : (C.withExterior Lo Lx hLo h).Q = C.Q := rfl
theorem withExterior_m : (C.withExterior Lo Lx hLo h).m = C.m := rfl
theorem withExterior_R : (C.withExterior Lo Lx hLo h).R = Lo * C.M := rfl

end

/-- **The exterior does not enter the estimates** of Proposition 10. -/
theorem Estimates.withExterior {C : LinkedCut V q} (h : C.Estimates ε Λ Λ' T) {Lo : Op V q}
    {Lx : TwoSided C.N C.Pᶜ q} {hLo : SupportedOn C.Nᶜ Lo}
    {hf : Lo * C.M = C.U.prod * gibbsRoot (C.Kn.sum + C.Kz.sum + C.X.sum) * Lx.prod * C.E.gate.op *
      C.Gs.gate.op} : (C.withExterior Lo Lx hLo hf).Estimates ε Λ Λ' T where
  time := h.time
  tail := h.tail
  norm_K := h.norm_K
  cost_G := h.cost_G
  cost_Gs := h.cost_Gs
  cost_E := h.cost_E
  quiet_G_out := h.quiet_G_out
  quiet_G_inn := h.quiet_G_inn
  quiet_GsG_out := h.quiet_GsG_out
  quiet_GsG_inn := h.quiet_GsG_inn
  quiet_Gs_inn := h.quiet_Gs_inn
  local_out := h.local_out
  local_inn := h.local_inn
  err_inv := h.err_inv
  err_out := h.err_out
  err_inn := h.err_inn
  inside := by
    obtain ⟨Zi, Si, Fi, Us, Zp, h⟩ := h.inside
    exact ⟨Zi, Si, Fi, Us, Zp, { h with }⟩

end LinkedCut

end GibbsDepth
