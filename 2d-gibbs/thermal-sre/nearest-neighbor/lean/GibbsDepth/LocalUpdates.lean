import GibbsDepth.LocalProjection
import GibbsDepth.OneAngle
import GibbsDepth.BlockEnsemble
import GibbsDepth.WordPhase
import GibbsDepth.Statement

/-!
# Preparation of a branch vector by local updates

Let `Ls` be a list of layers of local gates as in Section 20.1 (`PreparationList`) and `w` a word. The
product of all gates is `U Fs` with the product `U` of the unitary gates on the left and a list
`Fs = framedGates ℓ Ls` of weak gates (`gprod_eq_frame_mul`). This file prepares the unit vector in the
direction of `U Fs |w⟩`. It starts from `|w⟩`, includes the gates of `Fs` one at a time by local updates,
and applies `U` at the end.

**One update.** Let `φ` be the current unit vector and `χ` the one with one more gate `g`. Their overlap `c`
is at least `1/2`. If `|z| = 1` and `|z - 1| = 1/c`, the phase `z` on the line of `χ` followed by the phase
`z` on the line of `φ` maps `φ` to a unit multiple of `χ` (`two_phases`). The two lines are replaced by the
kernel projections of the rows near `g`, by Lemma 38. This is possible since the projections act on `A χ`
and `A' φ` with operators `A`, `A'` on the support of `g` of norm at most `3` (`exists_two_local_phases`).
So the only circuits that are needed are phases about kernel projections of local rows. They borrow blank
sites from a region beside the data and return them (`vnorm_borrow_le`).

**The hypotheses on circuits.** Both refer to a list `l` of gates. They are needed for the sublists of `Fs`.
* (H1) `PhaseCircuits`: circuits for the phases, with `T` borrowed sites.
* (H2) `WorkSpace`: circuits that make `T` sites near any site blank on the unit vector of `l`.

`workSpace_of_blank_circuits` derives (H2) from Lemma 46. `phaseCircuits_of_synthesis` and `workSpace_zero`
satisfy both without borrowed sites, at a depth that is exponential in the number of data sites.

**The lengths.** `ℓ ≤ X₀` are the first length and a bound for all lengths. The gates of `Fs` lie within
`ρ = K X₀ + K M ℓ` of the centers of their updates. The rows are kept up to the distance `X₁ ≥ ρ + r`, the
projections act up to the distance `Xd`, the borrowed sites lie within `Xw`, and all circuits of one update
within `X₂`. All of them are natural numbers, and the conditions on them are hypotheses.

**Main results**
* `exists_line_projection_framed`: Lemma 38 for all sublists of `Fs`, with the support of the projection.
* `exists_branch_circuit`: the unit vector of `Ls` is prepared from `|w⟩` at depth
  `(number of layers) * (4 X₂ + 1)² * (2 d₁ + 2 d₂) + frameDepth q K M ℓ`. The gates of a layer whose
  centers have one of `(4 X₂ + 1)²` colors are updated in parallel. The ideal vectors belong to a serial
  order, and the errors add since all circuits are unitary.

**Differences from the paper.** Section 23 updates a box with the block of a ratio of two products and one
phase about the old vector, and it keeps the unitary frame in the vectors. Here one update includes one gate,
no block of a ratio is needed, and the frame comes last. The price is the factor
`(number of layers) * (4 X₂ + 1)²` in the depth, where the paper has a constant number of colors.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

/-! ### Vectors and phases -/

namespace LocalUpdates

section Vectors
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem phase_mulVec (P : Matrix n n ℂ) (z : ℂ) (v : n → ℂ) : phase P z *ᵥ v = v + (z - 1) • (P *ᵥ v) := by
  rw [phase, add_mulVec, one_mulVec, smul_mulVec]

/-- Two phases on a vector differ by `|z - 1|` times the difference of the projections. -/
theorem vnorm_phase_sub (P P' : Matrix n n ℂ) (z : ℂ) (v : n → ℂ) :
    vnorm (phase P z *ᵥ v - phase P' z *ᵥ v) = ‖z - 1‖ * vnorm ((P - P') *ᵥ v) := by
  rw [phase_mulVec, phase_mulVec, add_sub_add_left_eq_sub, ← smul_sub, vnorm_smul, sub_mulVec]

omit [DecidableEq n] in
theorem vnorm_sub_le_add (u v w : n → ℂ) : vnorm (u - w) ≤ vnorm (u - v) + vnorm (v - w) := by
  have := vnorm_add_le (u - v) (v - w)
  rwa [sub_add_sub_cancel] at this

theorem vnorm_single (i : n) : vnorm (Pi.single i 1 : n → ℂ) = 1 := by simp [vnorm]

end Vectors

end LocalUpdates

open LocalUpdates

/-! ### Two phases move a unit vector to a nearby one -/

section TwoPhases
variable {n : Type*} [Fintype n] [DecidableEq n] {φ χ : n → ℂ} {z : ℂ}

/-- **The update by two phases.** For unit vectors `φ` and `χ` with overlap `c = |⟨χ, φ⟩| > 0` take `z` on the
unit circle with `|z - 1| = 1 / c`. The phase `z` on the line of `χ`, followed by the phase `z` on the line of
`φ`, maps `φ` to a unit multiple of `χ`. This is Eq. (36) for the projection `|χ⟩⟨χ|`. -/
theorem two_phases (hφ : vnorm φ = 1) (hχ : vnorm χ = 1) (hz : ‖z‖ = 1) (h0 : star χ ⬝ᵥ φ ≠ 0)
    (hz1 : ‖z - 1‖ = 1 / ‖star χ ⬝ᵥ φ‖) :
    phase (ket φ) z *ᵥ (phase (ket χ) z *ᵥ φ) = ((z - 1) * (star χ ⬝ᵥ φ)) • χ ∧
      ‖(z - 1) * (star χ ⬝ᵥ φ)‖ = 1 := by
  have h1 : vnorm (ket χ *ᵥ φ) = ‖star χ ⬝ᵥ φ‖ := by rw [ket_mulVec, vnorm_smul, hχ, mul_one]
  have h2 : ‖star χ ⬝ᵥ φ‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  refine ⟨?_, by rw [norm_mul, hz1, one_div, inv_mul_cancel₀ h2]⟩
  rw [one_angle (ket_isProj hχ) hφ hz (fun h => h2 (by rw [← h1, h, vnorm_zero])) (by rw [h1, hz1]),
    ket_mulVec, smul_smul]

/-- **Stability of the update.** Two operators `R₁` and `R₀`, the second one unitary, that act like the two
phases on the two vectors that occur, up to the errors `a` and `b`, map `φ` to a unit multiple of `χ` up to
the error `a + b`. -/
theorem two_phases_stable (hφ : vnorm φ = 1) (hχ : vnorm χ = 1) (hz : ‖z‖ = 1) (h0 : star χ ⬝ᵥ φ ≠ 0)
    (hz1 : ‖z - 1‖ = 1 / ‖star χ ⬝ᵥ φ‖) {R₀ R₁ : Matrix n n ℂ} (hR₀ : R₀ ∈ unitary (Matrix n n ℂ)) {a b : ℝ}
    (h₁ : vnorm (R₁ *ᵥ φ - phase (ket χ) z *ᵥ φ) ≤ a)
    (h₀ : vnorm (R₀ *ᵥ (phase (ket χ) z *ᵥ φ) - phase (ket φ) z *ᵥ (phase (ket χ) z *ᵥ φ)) ≤ b) :
    vnorm (R₀ *ᵥ (R₁ *ᵥ φ) - ((z - 1) * (star χ ⬝ᵥ φ)) • χ) ≤ a + b := by
  rw [← (two_phases hφ hχ hz h0 hz1).1]
  refine (vnorm_sub_le_add _ (R₀ *ᵥ (phase (ket χ) z *ᵥ φ)) _).trans (add_le_add ?_ h₀)
  rw [← mulVec_sub, vnorm_unitary_mulVec hR₀]
  exact h₁

end TwoPhases

/-! ### Work spins that are blank -/

section Blank
variable {V : Type*} {q : ℕ} [NeZero q]

/-- The vector `ψ` is blank on `A`: every word in its expansion has the letter `0` at the sites of `A`. -/
def Blank (A : Finset V) (ψ : Word V q → ℂ) : Prop := ∀ v, ψ v ≠ 0 → ∀ y ∈ A, v y = 0

variable [Fintype V] [DecidableEq V] {A B Q : Finset V} {ψ : Word V q → ℂ}

/-- Operators away from `A` keep the sites of `A` blank. -/
theorem Blank.mulVec {R : Op V q} (h : Blank A ψ) (hR : SupportedOn B R) (hd : Disjoint B A) :
    Blank A (R *ᵥ ψ) := fun v hv y hy => by
  obtain ⟨u, -, hu⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ u, R v u * ψ u ≠ 0 from hv)
  have h1 : AgreeOff B v u := by
    by_contra h1
    exact hu (by rw [hR.zero v u h1, zero_mul])
  rw [h1 y (Finset.disjoint_right.mp hd hy)]
  exact h u (right_ne_zero_of_mul hu) y hy

/-- **Borrowed work spins.** The operators `R₁` and `R₀` act on `B`. The circuits `V₁` and `V₀` do the same on
vectors that are blank on `A`, with the relative error `ε₁`. The unitary `W` acts on a set `Q` away from `B`
that contains `A`, and `W φ` is blank on `A` up to the error `ε₂`. Then `W† V₀ V₁ W` acts on the unit
vector `φ` like `R₀ R₁`, up to `4 ε₁ + 4 ε₂`. -/
theorem vnorm_borrow_le {W R₀ R₁ V₀ V₁ : Op V q} (hBQ : Disjoint B Q) (hAQ : A ⊆ Q)
    (hW : SupportedOn Q W) (hWu : W ∈ unitary (Op V q)) (hR₀ : SupportedOn B R₀)
    (hR₀u : R₀ ∈ unitary (Op V q)) (hR₁ : SupportedOn B R₁) (hR₁u : R₁ ∈ unitary (Op V q))
    (hV₀u : V₀ ∈ unitary (Op V q)) (hV₁u : V₁ ∈ unitary (Op V q)) {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁)
    (h₀ : ∀ ψ, Blank A ψ → vnorm (V₀ *ᵥ ψ - R₀ *ᵥ ψ) ≤ ε₁ * vnorm ψ)
    (h₁ : ∀ ψ, Blank A ψ → vnorm (V₁ *ᵥ ψ - R₁ *ᵥ ψ) ≤ ε₁ * vnorm ψ) {φ ω : Word V q → ℂ}
    (hφ : vnorm φ = 1) (hω : Blank A ω) (hWω : vnorm (W *ᵥ φ - ω) ≤ ε₂) :
    vnorm ((Wᴴ * V₀ * V₁ * W) *ᵥ φ - R₀ *ᵥ (R₁ *ᵥ φ)) ≤ 4 * ε₁ + 4 * ε₂ := by
  have hWs : Wᴴ ∈ unitary (Op V q) := Unitary.star_mem hWu
  rcases le_or_gt ε₂ 1 with hε₂ | hε₂
  swap
  · -- two unit vectors have distance at most `2`
    refine (vnorm_sub_le _ _).trans ?_
    rw [vnorm_unitary_mulVec (mul_mem (mul_mem (mul_mem hWs hV₀u) hV₁u) hWu), vnorm_unitary_mulVec hR₀u,
      vnorm_unitary_mulVec hR₁u, hφ]
    linarith
  have hBA : Disjoint B A := disjoint_of_subset_right hAQ hBQ
  have hω1 : vnorm ω ≤ 2 := by
    have h2 := abs_vnorm_sub_vnorm_le (W *ᵥ φ) ω
    rw [vnorm_unitary_mulVec hWu, hφ] at h2
    linarith [(abs_le.mp h2).1]
  -- one circuit on a vector that is nearly blank
  have key : ∀ {R C : Op V q}, SupportedOn B R → R ∈ unitary (Op V q) → C ∈ unitary (Op V q) →
      (∀ ψ, Blank A ψ → vnorm (C *ᵥ ψ - R *ᵥ ψ) ≤ ε₁ * vnorm ψ) → ∀ {v u : Word V q → ℂ}, Blank A u →
      vnorm u ≤ 2 → vnorm (W *ᵥ v - u) ≤ ε₂ →
      vnorm (C *ᵥ (W *ᵥ v) - W *ᵥ (R *ᵥ v)) ≤ 2 * ε₁ + 2 * ε₂ := by
    intro R C hR hRu hCu hC v u hu hu2 hvu
    have hcomm : W *ᵥ (R *ᵥ v) = R *ᵥ (W *ᵥ v) := by
      rw [mulVec_mulVec, mulVec_mulVec, hR.mul_comm hW hBQ]
    rw [hcomm]
    have e1 : vnorm (C *ᵥ (W *ᵥ v) - C *ᵥ u) ≤ ε₂ := by
      rwa [← mulVec_sub, vnorm_unitary_mulVec hCu]
    have e2 : vnorm (R *ᵥ u - R *ᵥ (W *ᵥ v)) ≤ ε₂ := by
      rwa [← mulVec_sub, vnorm_unitary_mulVec hRu, vnorm_sub_comm]
    have e3 := (hC u hu).trans (mul_le_mul_of_nonneg_left hu2 hε₁)
    have e4 := vnorm_sub_le_add (C *ᵥ (W *ᵥ v)) (C *ᵥ u) (R *ᵥ (W *ᵥ v))
    have e5 := vnorm_sub_le_add (C *ᵥ u) (R *ᵥ u) (R *ᵥ (W *ᵥ v))
    linarith
  have k1 := key hR₁ hR₁u hV₁u h₁ hω hω1 hWω
  have k0 := key hR₀ hR₀u hV₀u h₀ (v := R₁ *ᵥ φ) (hω.mulVec hR₁ hBA)
    (by rwa [vnorm_unitary_mulVec hR₁u]) (by
      rw [mulVec_mulVec, ← hR₁.mul_comm hW hBQ, ← mulVec_mulVec, ← mulVec_sub, vnorm_unitary_mulVec hR₁u]
      exact hWω)
  have e : (Wᴴ * V₀ * V₁ * W) *ᵥ φ - R₀ *ᵥ (R₁ *ᵥ φ) =
      Wᴴ *ᵥ (V₀ *ᵥ (V₁ *ᵥ (W *ᵥ φ)) - W *ᵥ (R₀ *ᵥ (R₁ *ᵥ φ))) := by
    have hWW : Wᴴ * W = 1 := Unitary.star_mul_self_of_mem hWu
    rw [mulVec_sub, mulVec_mulVec _ Wᴴ W, hWW, one_mulVec]
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  rw [e, vnorm_unitary_mulVec hWs]
  refine (vnorm_sub_le_add _ (V₀ *ᵥ (W *ᵥ (R₁ *ᵥ φ))) _).trans ?_
  have k1' : vnorm (V₀ *ᵥ (V₁ *ᵥ (W *ᵥ φ)) - V₀ *ᵥ (W *ᵥ (R₁ *ᵥ φ))) ≤ 2 * ε₁ + 2 * ε₂ := by
    rwa [← mulVec_sub, vnorm_unitary_mulVec hV₀u]
  linarith

end Blank

/-! ### The unit vector of a list of gates -/

section GateVec
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {w : Word V q} {l l' l₀ l₁ : List (Gate V q)}
  {g : Gate V q}

/-- The unit vector in the direction of `gprod l |w⟩`. The last gate of the list acts first. -/
def gateVec (w : Word V q) (l : List (Gate V q)) : Word V q → ℂ :=
  normalize (gprod l *ᵥ Pi.single w 1)

theorem gprod_mulVec_single_ne_zero (w : Word V q) (l : List (Gate V q)) :
    gprod l *ᵥ (Pi.single w 1 : Word V q → ℂ) ≠ 0 := fun h => by
  have h1 := congrArg (ginv l *ᵥ ·) h
  simp only [mulVec_mulVec, ginv_mul_gprod, one_mulVec, mulVec_zero] at h1
  have h2 := congrFun h1 w
  rw [Pi.single_eq_same, Pi.zero_apply] at h2
  exact one_ne_zero h2

theorem vnorm_gateVec (w : Word V q) (l : List (Gate V q)) : vnorm (gateVec w l) = 1 :=
  vnorm_normalize (gprod_mulVec_single_ne_zero w l)

theorem gateVec_nil (w : Word V q) : gateVec w [] = Pi.single w 1 := by
  rw [gateVec, gprod_nil, one_mulVec, normalize, vnorm_single, Complex.ofReal_one, inv_one, one_smul]

theorem exists_gateVec_eq_smul (w : Word V q) (l : List (Gate V q)) :
    ∃ a : ℂ, gateVec w l = a • (gprod l *ᵥ Pi.single w 1) := ⟨_, rfl⟩

/-- A scalar factor of the product changes the unit vector by a phase. -/
theorem exists_gateVec_eq_phase {a : ℂ} (ha : a ≠ 0) (h : gprod l' = a • gprod l) :
    ∃ θ : ℂ, ‖θ‖ = 1 ∧ gateVec w l' = θ • gateVec w l := by
  refine ⟨((‖a‖ : ℝ) : ℂ)⁻¹ * a, ?_, ?_⟩
  · rw [norm_mul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]
  · rw [gateVec, gateVec, h, smul_mulVec, normalize, normalize, vnorm_smul, smul_smul, smul_smul]
    congr 1
    push_cast
    rw [mul_inv]; ring

/-- One more gate, for the unit vectors. -/
theorem op_mulVec_gateVec (h : gprod l₁ = g.op * gprod l₀) :
    g.op *ᵥ gateVec w l₀ = ((vnorm (g.op *ᵥ gateVec w l₀) : ℝ) : ℂ) • gateVec w l₁ := by
  set u : Word V q → ℂ := gprod l₀ *ᵥ Pi.single w 1 with hu
  have hu0 : (vnorm u : ℂ) ≠ 0 := by
    exact_mod_cast fun h0 => gprod_mulVec_single_ne_zero w l₀ (vnorm_eq_zero.mp h0)
  have h1 : gprod l₁ *ᵥ Pi.single w 1 = g.op *ᵥ u := by rw [h, hu, mulVec_mulVec]
  have h2 : (vnorm (g.op *ᵥ u) : ℂ) ≠ 0 := by
    rw [← h1]
    exact_mod_cast fun h0 => gprod_mulVec_single_ne_zero w l₁ (vnorm_eq_zero.mp h0)
  have h3 : gateVec w l₀ = ((vnorm u)⁻¹ : ℂ) • u := rfl
  have h4 : gateVec w l₁ = ((vnorm (g.op *ᵥ u))⁻¹ : ℂ) • (g.op *ᵥ u) := by rw [gateVec, h1, normalize]
  rw [h3, h4, mulVec_smul, vnorm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (vnorm_nonneg u),
    smul_smul]
  congr 1
  push_cast
  rw [mul_assoc, mul_inv_cancel₀ h2, mul_one]

/-- **The update with localized projections.** Let `φ` and `χ` be the unit vectors of the lists `l₀` and `l₁`,
where `l₁` has one more gate `g` with `‖g - 1‖ + ‖g⁻¹ - 1‖ ≤ 1/4`. Let `P₀` and `P₁` be operators that act
like the projections onto the lines of `φ` and `χ`, up to the error `κ`, on all vectors `A φ` and `A χ` with
a contraction `A` on a set `X` that contains the support of `g`. Then the phases about `P₁` and `P₀` map `φ`
to a unit multiple of `χ` up to the error `10 κ`.

The first phase acts on `φ = A₁ χ` with `A₁ = ‖g φ‖ g⁻¹`, and the second one on
`φ + (z - 1) ⟨χ, φ⟩ χ = A₀ φ` with `A₀ = 1 + (z - 1) ⟨χ, φ⟩ ‖g φ‖⁻¹ g`. Both operators act on the support of
`g`, with norms at most `2` and `3`. -/
theorem exists_two_local_phases (hl : gprod l₁ = g.op * gprod l₀) (hg : g.size ≤ 1 / 4) {X : Finset V}
    (hX : g.supp ⊆ X) {P₀ P₁ : Op V q} (hP₀ : IsProj P₀) {κ : ℝ}
    (h₀ : ∀ A : Op V q, SupportedOn X A → ‖A‖ ≤ 1 →
      vnorm ((P₀ - ket (gateVec w l₀)) *ᵥ (A *ᵥ gateVec w l₀)) ≤ κ)
    (h₁ : ∀ A : Op V q, SupportedOn X A → ‖A‖ ≤ 1 →
      vnorm ((P₁ - ket (gateVec w l₁)) *ᵥ (A *ᵥ gateVec w l₁)) ≤ κ) :
    ∃ z θ : ℂ, ‖z‖ = 1 ∧ ‖θ‖ = 1 ∧
      vnorm (phase P₀ z *ᵥ (phase P₁ z *ᵥ gateVec w l₀) - θ • gateVec w l₁) ≤ 10 * κ := by
  set φ := gateVec w l₀ with hφdef
  set χ := gateVec w l₁ with hχdef
  have hφ : vnorm φ = 1 := vnorm_gateVec w l₀
  have hχ : vnorm χ = 1 := vnorm_gateVec w l₁
  have hop : ‖g.op - 1‖ ≤ 1 / 4 := g.norm_op_sub_one_le.trans hg
  have hinv : ‖g.inv - 1‖ ≤ 1 / 4 := g.norm_inv_sub_one_le.trans hg
  have hone : ‖(1 : Op V q)‖ ≤ 1 := GateCalculus.norm_one_le
  have hopn : ‖g.op‖ ≤ 5 / 4 := by
    have := norm_add_le (g.op - 1) 1
    rw [sub_add_cancel] at this
    linarith
  have hinvn : ‖g.inv‖ ≤ 5 / 4 := by
    have := norm_add_le (g.inv - 1) 1
    rw [sub_add_cancel] at this
    linarith
  -- the length of `g φ`
  set s : ℝ := vnorm (g.op *ᵥ φ) with hs
  have hstep : g.op *ᵥ φ = (s : ℂ) • χ := op_mulVec_gateVec hl
  have hsub : vnorm (g.op *ᵥ φ - φ) ≤ 1 / 4 := by
    have e : g.op *ᵥ φ - φ = (g.op - 1) *ᵥ φ := by rw [sub_mulVec, one_mulVec]
    rw [e]
    refine (vnorm_mulVec_le _ _).trans ?_
    rw [hφ, mul_one]
    exact hop
  have hs1 := abs_vnorm_sub_vnorm_le (g.op *ᵥ φ) φ
  rw [hφ, ← hs] at hs1
  obtain ⟨hs2, hs3⟩ := abs_le.mp (hs1.trans hsub)
  have hs0 : 0 < s := by linarith
  have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  -- the overlap of the two vectors
  set o : ℂ := star χ ⬝ᵥ φ with ho
  have ho1 : (s : ℂ) * star o = 1 + star φ ⬝ᵥ (g.op *ᵥ φ - φ) := by
    have e1 : star φ ⬝ᵥ (g.op *ᵥ φ) = (s : ℂ) * star o := by
      rw [hstep, dotProduct_smul, smul_eq_mul, ho, star_dotProduct]
    rw [dotProduct_sub, e1, star_dotProduct_self, hφ]
    simp
  have ho2 : 1 / 2 ≤ ‖o‖ := by
    have e2 : ‖star φ ⬝ᵥ (g.op *ᵥ φ - φ)‖ ≤ 1 / 4 := by
      refine (abs_inner_le _ _).trans ?_
      rw [hφ, one_mul]
      exact hsub
    have e3 : 1 ≤ ‖(s : ℂ) * star o‖ + ‖star φ ⬝ᵥ (g.op *ᵥ φ - φ)‖ := by
      have := norm_sub_le ((s : ℂ) * star o) (star φ ⬝ᵥ (g.op *ᵥ φ - φ))
      rwa [ho1, add_sub_cancel_right, norm_one, ← ho1] at this
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le, norm_star] at e3
    nlinarith [norm_nonneg o]
  have ho0 : o ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  obtain ⟨z, hz, hz1⟩ := exists_angle ho2
  have hz2 : ‖z - 1‖ ≤ 2 := by
    rw [hz1, div_le_iff₀ (by linarith)]
    linarith
  -- bounded operators in place of contractions
  have hscale : ∀ {P : Op V q} {ψ : Word V q → ℂ}, (∀ A : Op V q, SupportedOn X A → ‖A‖ ≤ 1 →
      vnorm ((P - ket ψ) *ᵥ (A *ᵥ ψ)) ≤ κ) → ∀ {A : Op V q} {a : ℝ}, 0 < a → SupportedOn X A → ‖A‖ ≤ a →
      vnorm ((P - ket ψ) *ᵥ (A *ᵥ ψ)) ≤ a * κ := by
    intro P ψ hP A a ha hA hAa
    have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have e : A = (a : ℂ) • ((a : ℂ)⁻¹ • A) := by rw [smul_smul, mul_inv_cancel₀ hac, one_smul]
    have h2 := hP ((a : ℂ)⁻¹ • A) (hA.smul _) (by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le, inv_mul_le_iff₀ ha, mul_one]
      exact hAa)
    rw [e, smul_mulVec, mulVec_smul, vnorm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le]
    exact mul_le_mul_of_nonneg_left h2 ha.le
  refine ⟨z, (z - 1) * o, hz, (two_phases hφ hχ hz ho0 hz1).2, ?_⟩
  have hκ : 0 ≤ κ := (vnorm_nonneg _).trans (h₀ 0 (supportedOn_zero X) (by simp))
  -- the first phase acts on `φ = A₁ χ`
  have eφ : φ = ((s : ℂ) • g.inv) *ᵥ χ := by
    rw [smul_mulVec, ← mulVec_smul, ← hstep, mulVec_mulVec, g.inv_op, one_mulVec]
  have b₁ : vnorm (phase P₁ z *ᵥ φ - phase (ket χ) z *ᵥ φ) ≤ 4 * κ := by
    rw [vnorm_phase_sub]
    have h2 := hscale h₁ (A := (s : ℂ) • g.inv) (a := 2) two_pos ((g.supp_inv.mono hX).smul _) (by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
      nlinarith [norm_nonneg g.inv])
    rw [← eφ] at h2
    calc _ ≤ 2 * (2 * κ) := mul_le_mul hz2 h2 (vnorm_nonneg _) zero_le_two
      _ = _ := by ring
  -- the second phase acts on `A₀ φ`
  have eχ : phase (ket χ) z *ᵥ φ = (1 + ((z - 1) * o * (s : ℂ)⁻¹) • g.op) *ᵥ φ := by
    rw [phase_mulVec, ket_mulVec, ← ho, add_mulVec, one_mulVec, smul_mulVec, hstep, smul_smul, smul_smul]
    congr 2
    rw [mul_assoc ((z - 1) * o), inv_mul_cancel₀ hsc, mul_one]
  have b₀ : vnorm (phase P₀ z *ᵥ (phase (ket χ) z *ᵥ φ) - phase (ket φ) z *ᵥ (phase (ket χ) z *ᵥ φ)) ≤
      6 * κ := by
    rw [vnorm_phase_sub, eχ]
    have h2 := hscale h₀ (A := 1 + ((z - 1) * o * (s : ℂ)⁻¹) • g.op) (a := 3) three_pos
      ((SupportedOn.one X).add ((g.supp_op.mono hX).smul _)) (by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_mul, (two_phases hφ hχ hz ho0 hz1).2, one_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hs0.le]
        have h3 : s⁻¹ ≤ 4 / 3 := by
          rw [inv_le_comm₀ hs0 (by norm_num)]
          norm_num
          linarith
        have h4 : s⁻¹ * ‖g.op‖ ≤ 4 / 3 * (5 / 4) :=
          mul_le_mul h3 hopn (norm_nonneg _) (by norm_num)
        linarith)
    calc _ ≤ 2 * (3 * κ) := mul_le_mul hz2 h2 (vnorm_nonneg _) zero_le_two
      _ = _ := by ring
  refine (two_phases_stable hφ hχ hz ho0 hz1 (phase_mem_unitary hP₀ hz) b₁ b₀).trans_eq ?_
  ring

end GateVec

/-! ### Supports of the row projections -/

section Supports
variable {V ι : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- The projection onto the common kernel of the rows in `J` acts where these rows act. -/
theorem supportedOn_rowProj {Q : ι → Op V q} {J : Finset ι} {Z : Finset V}
    (h : ∀ i ∈ J, SupportedOn Z (Q i)) : SupportedOn Z (rowProj Q J) := by
  have h1 := (supportedOn_compl_iff_commute (Z := Zᶜ) (A := rowProj Q J)).mpr fun U hU hUs => ?_
  · rwa [compl_compl] at h1
  · have hUU : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hU
    have hUU' : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
    have e1 : rowProj (fun i => U * Q i * Uᴴ) J = rowProj Q J :=
      (rowProj_isProj _ J).eq_rowProj fun v => rowProj_mulVec_eq_self_iff.trans
        (forall₂_congr fun i hi => by
          rw [hUs.mul_comm (h i hi) disjoint_compl_left, Matrix.mul_assoc, hUU, Matrix.mul_one])
    have e2 := rowProj_unitary_conj hU Q J
    rw [e1] at e2
    change _ * _ = _ * _
    conv_lhs => rw [e2]
    rw [Matrix.mul_assoc, hUU', Matrix.mul_one]

theorem supportedOn_phase {P : Op V q} {Z : Finset V} (h : SupportedOn Z P) (z : ℂ) :
    SupportedOn Z (phase P z) := (SupportedOn.one Z).add (h.smul _)

end Supports

/-! ### The weak gates of a branch in the frame of its unitary gates -/

/-- The weak gates of a list of layers, conjugated by the unitary gates that act before them, as one list
`Fs`. By `gprod_eq_frame_mul` the product of all gates is `U Fs` with the product `U` of the unitary gates
on the left. -/
def framedGates {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} (ℓ : ℕ)
    (Ls : List (ℕ × List (Gate V q))) : List (Gate V q) :=
  ((LocalProjection.framedLayers ℓ Ls).map Prod.snd).flatten

/-- The cones of the framed list have radius at most `coneConst K M` times the largest length. -/
def coneConst (K M : ℕ) : ℕ := (K + 2 * (K * M)) * M + 1

/-- **Lemma 38 without the frame, for all sublists**, together with the support of the projection. The
constants `K`, `M`, `c` of a preparation list determine a length `ℓ₀` and a rate `c₂ > 0`. Let `l` be any
sublist of the framed list, in the inherited order, and let `ψ` be the unit vector in the direction of
`gprod l |w⟩`. Keep the rows of `l` at the sites `J`.
* If `A` is a contraction on `X` and all sites off `J` have distance at least `r` from `X`, then
  `‖(P_J - |ψ⟩⟨ψ|) A ψ‖ ≤ (2 + 64 |X|) e^{-c₂ r log ℓ}`.
* If no length exceeds `X₀`, then `P_J` acts on the `coneConst K M * X₀`-neighborhood of `J`. -/
theorem exists_line_projection_framed (K M : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ (ℓ₀ : ℕ) (c₂ : ℝ), 1 ≤ ℓ₀ ∧ 0 < c₂ ∧
    ∀ {L q ℓ : ℕ} [NeZero L] {Ls : List (ℕ × List (Gate (Site L) q))}, ℓ₀ ≤ ℓ →
      PreparationList Site.dist K M ℓ c Ls → ∀ {l : List (Gate (Site L) q)}, l.Sublist (framedGates ℓ Ls) →
      ∀ (w : Word (Site L) q) (J : Finset (Site L)),
        (∀ (X : Finset (Site L)) {A : Op (Site L) q} {r : ℕ}, SupportedOn X A → ‖A‖ ≤ 1 →
          (∀ i ∉ J, ∀ x ∈ X, r ≤ Site.dist x i) →
          vnorm ((rowProj (gateRow l w) J - ket (gateVec w l)) *ᵥ (A *ᵥ gateVec w l)) ≤
            (2 + 64 * #X) * Real.exp (-(c₂ * (r * Real.log ℓ)))) ∧
        ∀ X₀, ℓ ≤ X₀ → (∀ p ∈ Ls, p.1 ≤ X₀) →
          SupportedOn (nbhd J (coneConst K M * X₀)) (rowProj (gateRow l w) J) := by
  obtain ⟨ℓ₁, h1, h2⟩ := exists_line_projection (coneConst K M) 4 2 (Nat.succ_le_succ (Nat.zero_le _))
    (half_pos hc)
  obtain ⟨ℓ₂, -, h4⟩ := LocalProjection.exists_radiusTail_le (coneConst K M + K * M) (M * 4) 2 hc
  have hC0 : (0 : ℝ) < coneConst K M := by exact_mod_cast Nat.succ_pos _
  refine ⟨max ℓ₁ ℓ₂, c / 2 / (1600 * coneConst K M), h1.trans (le_max_left _ _), by positivity, ?_⟩
  intro L q ℓ _ Ls hℓ h l hl w J
  have hℓ1 := (le_max_left _ _).trans hℓ
  have hW := LocalProjection.weakLayers_framedLayers Site.isDist h (h1.trans hℓ1) card_distBall_site_le
    (Nat.le_succ _ : _ ≤ coneConst K M) (h4 ℓ ((le_max_right _ _).trans hℓ))
  -- the sublist comes from layerwise sublists
  have e1 : framedGates ℓ Ls = (radiusLayers (LocalProjection.framedLayers ℓ Ls)).flatten.map Prod.snd :=
    (map_snd_flatten_radiusLayers _).symm
  rw [e1] at hl
  obtain ⟨l', hl', rfl⟩ := List.sublist_map_iff.mp hl
  obtain ⟨ls, hls, rfl⟩ := exists_forall₂_sublist hl'
  have hW' := hW.sublist hls
  refine ⟨fun X {A r} hA hA1 hr => ?_, fun X₀ hX₀ hlen => ?_⟩
  · have h5 := h2 hℓ1 Site.isDist card_distBall_site_le hW' w (vnorm_gateVec w _)
      (exists_gateVec_eq_smul w _) J X hA hA1 hr
    refine h5.trans_eq ?_
    norm_num
  · -- all radii are at most `X₀`
    have hrad : ∀ e ∈ ls.flatten, e.1 < X₀ + 1 := fun e he => by
      obtain ⟨m, hm, hem⟩ := List.mem_flatten.mp (hl'.subset he)
      obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hm
      obtain ⟨g, _, rfl⟩ := List.mem_map.mp hem
      obtain ⟨p, hp, _, _, h6, _⟩ := LocalProjection.mem_framedLayers hp'
      exact Nat.lt_succ_of_le (h6.trans_le (hlen p hp))
    refine supportedOn_rowProj fun i hi => ?_
    rw [LocalProjection.gateRow_eq_partialRow hrad]
    refine (LocalProjection.supportedOn_partialRow Site.isDist hW' hX₀ (supportedOn_wrongLetter w i)).mono ?_
    rw [distBall_site_eq_nbhd]
    exact nbhd_mono (singleton_subset_iff.mpr hi) le_rfl

/-! ### The two hypotheses on circuits -/

section Hypotheses
variable {L q : ℕ} [NeZero L] [NeZero q]

/-- **Circuits for the phases (hypothesis H1)**, for a list `l` of gates and a word `w`.

For every site `x` and every `z` on the unit circle the phase `1 + (z - 1) P` about the projection `P` onto
the common kernel of the rows of `l` at the sites within `X₁` of `x` has a circuit with `T` borrowed sites.
In detail: let `A` be any set of `T` sites within `Xw` of `x` that does not meet the ball of radius `Xd`,
where `P` acts. Then there is a circuit of depth at most `d` on the ball of radius `X₂` about `x` that acts
like the phase on all vectors that are blank on `A`, with the relative error `ε`.

The lengths are meant in the order `X₁ ≤ Xd ≤ Xw ≤ X₂`. By `exists_box_around` a square about `x` contains
the ball of radius `Xw` and lies in the ball of radius `2 Xw`, so `X₂ = 2 Xw` leaves room for routing. -/
def PhaseCircuits (w : Word (Site L) q) (X₁ Xd Xw X₂ T d : ℕ) (ε : ℝ) (l : List (Gate (Site L) q)) : Prop :=
  ∀ (x : Site L) (z : ℂ), ‖z‖ = 1 → ∀ A : Finset (Site L), #A = T → A ⊆ nbhd {x} Xw →
    Disjoint (nbhd {x} Xd) A → ∃ U : Op (Site L) q, DepthOn (nbhd {x} X₂) d U ∧
      ∀ ψ : Word (Site L) q → ℂ, Blank A ψ →
        vnorm (U *ᵥ ψ - phase (rowProj (gateRow l w) (nbhd {x} X₁)) z *ᵥ ψ) ≤ ε * vnorm ψ

/-- **Work space (hypothesis H2)**, for a list `l` of gates and a word `w`.

For every site `x` there is a region `Q` within `Xw` of `x`, for example a square, that does not meet the
ball of radius `Xd` about `x`, and a circuit of depth at most `d` on `Q` which makes `T` sites `A` of `Q`
blank on the unit vector in the direction of `gprod l |w⟩`, up to the error `ε`. By
`workSpace_of_blank_circuits` this follows from Lemma 46. -/
def WorkSpace (w : Word (Site L) q) (Xd Xw T d : ℕ) (ε : ℝ) (l : List (Gate (Site L) q)) : Prop :=
  ∀ x : Site L, ∃ (Q A : Finset (Site L)) (W : Op (Site L) q) (ω : Word (Site L) q → ℂ),
    Q ⊆ nbhd {x} Xw ∧ Disjoint (nbhd {x} Xd) Q ∧ A ⊆ Q ∧ #A = T ∧ DepthOn Q d W ∧
      Blank A ω ∧ vnorm (W *ᵥ gateVec w l - ω) ≤ ε

end Hypotheses

namespace LocalUpdates

section Update
variable {L q : ℕ} [NeZero L] [NeZero q] {w : Word (Site L) q} {ρ X₁ Xd Xw X₂ T d₁ d₂ : ℕ} {ε₁ ε₂ κ : ℝ}
  {l l₀ l₁ : List (Gate (Site L) q)} {g : Gate (Site L) q} {x : Site L}

/-- What the updates use about a list of gates: the projections are localized (Lemma 38), they act on the
balls of radius `Xd`, and the two hypotheses on circuits hold. -/
structure Ready (w : Word (Site L) q) (ρ X₁ Xd Xw X₂ T d₁ d₂ : ℕ) (ε₁ ε₂ κ : ℝ)
    (l : List (Gate (Site L) q)) : Prop where
  line : ∀ (x : Site L) (A : Op (Site L) q), SupportedOn (nbhd {x} ρ) A → ‖A‖ ≤ 1 →
    vnorm ((rowProj (gateRow l w) (nbhd {x} X₁) - ket (gateVec w l)) *ᵥ (A *ᵥ gateVec w l)) ≤ κ
  supp : ∀ x : Site L, SupportedOn (nbhd {x} Xd) (rowProj (gateRow l w) (nbhd {x} X₁))
  phases : PhaseCircuits w X₁ Xd Xw X₂ T d₁ ε₁ l
  work : WorkSpace w Xd Xw T d₂ ε₂ l

/-- **One update.** The list `l₁` has one more gate `g`, within `ρ` of the site `x`. A circuit of depth
`2 d₁ + 2 d₂` on the ball of radius `X₂` about `x` maps the unit vector of `l₀` to a unit multiple of the
unit vector of `l₁`, up to the error `4 ε₁ + 4 ε₂ + 10 κ`. -/
theorem exists_update (h₀ : Ready w ρ X₁ Xd Xw X₂ T d₁ d₂ ε₁ ε₂ κ l₀)
    (h₁ : Ready w ρ X₁ Xd Xw X₂ T d₁ d₂ ε₁ ε₂ κ l₁) (hε₁ : 0 ≤ ε₁) (hX : Xw ≤ X₂)
    (hl : gprod l₁ = g.op * gprod l₀) (hg : g.size ≤ 1 / 4) (hx : g.supp ⊆ nbhd {x} ρ) :
    ∃ U : Op (Site L) q, DepthOn (nbhd {x} X₂) (2 * d₁ + 2 * d₂) U ∧ ∃ θ : ℂ, ‖θ‖ = 1 ∧
      vnorm (U *ᵥ gateVec w l₀ - θ • gateVec w l₁) ≤ 4 * ε₁ + 4 * ε₂ + 10 * κ := by
  obtain ⟨z, θ, hz, hθ, h2⟩ := exists_two_local_phases (w := w) hl hg hx
    (rowProj_isProj (gateRow l₀ w) (nbhd {x} X₁)) (P₁ := rowProj (gateRow l₁ w) (nbhd {x} X₁))
    (h₀.line x) (h₁.line x)
  obtain ⟨Q, A, W, ω, hQ, hdQ, hAQ, hAT, hW, hω, hWω⟩ := h₀.work x
  have hAw := hAQ.trans hQ
  have hdA := disjoint_of_subset_right hAQ hdQ
  obtain ⟨V₀, hV₀, hV₀'⟩ := h₀.phases x z hz A hAT hAw hdA
  obtain ⟨V₁, hV₁, hV₁'⟩ := h₁.phases x z hz A hAT hAw hdA
  have hWX := hW.mono_region (hQ.trans (nbhd_mono Subset.rfl hX))
  refine ⟨Wᴴ * V₀ * V₁ * W, ((((hWX.conjTranspose.mul hV₀).mul hV₁).mul hWX).mono_depth (by omega)),
    θ, hθ, ?_⟩
  have h3 := vnorm_borrow_le hdQ hAQ hW.supportedOn hW.unitary (supportedOn_phase (h₀.supp x) z)
    (phase_mem_unitary (rowProj_isProj _ _) hz) (supportedOn_phase (h₁.supp x) z)
    (phase_mem_unitary (rowProj_isProj _ _) hz) hV₀.unitary hV₁.unitary hε₁ hV₀' hV₁'
    (vnorm_gateVec w l₀) hω hWω
  exact (vnorm_sub_le_add _ _ _).trans (add_le_add h3 h2)

/-- **One round.** The gates at the positions `cs` have centers with disjoint balls of radius `X₂`. The list
`l s` contains the gates at the positions `s`, for every end `s` of `cs`. The updates that belong to this
serial order act on disjoint regions. They run in parallel, and their errors add. -/
theorem exists_round {ι : Type*} {cs : List ι} {G : ι → Gate (Site L) q} {x : ι → Site L}
    {l : List ι → List (Gate (Site L) q)}
    (hl : ∀ i s, (i :: s) <:+ cs → gprod (l (i :: s)) = (G i).op * gprod (l s))
    (hready : ∀ s, s <:+ cs → Ready w ρ X₁ Xd Xw X₂ T d₁ d₂ ε₁ ε₂ κ (l s)) (hε₁ : 0 ≤ ε₁) (hX : Xw ≤ X₂)
    (hfar : cs.Pairwise fun i j => Disjoint (nbhd {x i} X₂) (nbhd {x j} X₂))
    (hsize : ∀ i ∈ cs, (G i).size ≤ 1 / 4) (hsupp : ∀ i ∈ cs, (G i).supp ⊆ nbhd {x i} ρ) :
    ∃ U : Op (Site L) q, DepthOn (suppUnion (fun i => nbhd {x i} X₂) cs) (2 * d₁ + 2 * d₂) U ∧
      ∃ θ : ℂ, ‖θ‖ = 1 ∧ vnorm (U *ᵥ gateVec w (l []) - θ • gateVec w (l cs)) ≤
        cs.length * (4 * ε₁ + 4 * ε₂ + 10 * κ) := by
  induction cs with
  | nil =>
    refine ⟨1, .one _ _, 1, norm_one, ?_⟩
    rw [one_mulVec, one_smul, sub_self, vnorm_zero]
    simp
  | cons i s ih =>
    obtain ⟨hi, hfar'⟩ := List.pairwise_cons.mp hfar
    have hs : s <:+ i :: s := List.suffix_cons i s
    obtain ⟨U, hU, θ, hθ, h1⟩ := ih (fun j t ht => hl j t (ht.trans hs)) (fun t ht => hready t (ht.trans hs))
      hfar' (fun j hj => hsize j (List.mem_cons_of_mem i hj)) fun j hj => hsupp j (List.mem_cons_of_mem i hj)
    obtain ⟨V, hV, θ', hθ', h2⟩ := exists_update (hready s hs) (hready _ List.suffix_rfl) hε₁ hX
      (hl i s List.suffix_rfl) (hsize i List.mem_cons_self) (hsupp i List.mem_cons_self)
    refine ⟨V * U, hV.par (disjoint_suppUnion_right.mpr hi) hU, θ * θ',
      by rw [norm_mul, hθ, hθ', one_mul], ?_⟩
    have e1 : vnorm ((V * U) *ᵥ gateVec w (l []) - V *ᵥ (θ • gateVec w (l s))) ≤
        s.length * (4 * ε₁ + 4 * ε₂ + 10 * κ) := by
      rwa [← mulVec_mulVec, ← mulVec_sub, vnorm_unitary_mulVec hV.unitary]
    have e2 : vnorm (V *ᵥ (θ • gateVec w (l s)) - (θ * θ') • gateVec w (l (i :: s))) ≤
        4 * ε₁ + 4 * ε₂ + 10 * κ := by
      rwa [mulVec_smul, ← smul_smul, ← smul_sub, vnorm_smul, hθ, one_mul]
    refine (vnorm_sub_le_add _ _ _).trans ((add_le_add e1 e2).trans_eq ?_)
    rw [List.length_cons]
    push_cast
    ring

end Update

/-! ### Colors of the sites -/

/-- **Coloring of the sites** with `(4 X + 1)²` colors. The balls of radius `X` about different sites of one
color are disjoint. -/
theorem exists_site_coloring (L X : ℕ) [NeZero L] : ∃ color : Site L → Fin ((4 * X + 1) ^ 2),
    ∀ a b, a ≠ b → color a = color b → Disjoint (nbhd {a} X) (nbhd {b} X) := by
  obtain ⟨D, hD⟩ : ∃ D, (4 * X + 1) ^ 2 = D + 1 :=
    ⟨(4 * X + 1) ^ 2 - 1, (Nat.succ_pred_eq_of_pos (by positivity)).symm⟩
  rw [hD]
  obtain ⟨c, hc⟩ := exists_coloring (fun a b : Site L => Site.dist a b ≤ 2 * X)
    (fun a b h => (Site.dist_comm b a).trans_le h) (D := D) fun a => by
      have h1 : #({b | b ≠ a ∧ Site.dist a b ≤ 2 * X} : Finset (Site L)) < #(nbhd {a} (2 * X)) := by
        refine card_lt_card ⟨fun b hb => mem_nbhd_singleton.mpr (mem_filter.mp hb).2.2, fun h => ?_⟩
        have h2 : a ∈ nbhd {a} (2 * X) := subset_nbhd _ _ (mem_singleton_self a)
        exact (mem_filter.mp (h h2)).2.1 rfl
      have h2 := card_nbhd_singleton_le a (2 * X)
      rw [show 2 * (2 * X) + 1 = 4 * X + 1 by ring, hD] at h2
      exact Nat.lt_succ_iff.mp (h1.trans_le h2)
  refine ⟨c, fun a b hab h => ?_⟩
  rw [disjoint_nbhd_nbhd, disjoint_singleton_left, mem_nbhd_singleton, Site.dist_comm]
  exact fun h1 => hc a b hab (by omega) h

/-! ### Lists of commuting gates -/

section Lists
variable {α : Type*}

theorem filter_eq_singleton [DecidableEq α] {m : List α} (h : m.Nodup) {a : α} (ha : a ∈ m) :
    m.filter (fun b => decide (b = a)) = [a] := by
  induction m with
  | nil => simp at ha
  | cons b m ih =>
    obtain ⟨hb, hm⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp ha with rfl | ha
    · rw [List.filter_cons_of_pos (by simp), List.filter_eq_nil_iff.mpr]
      intro c hc
      simpa using fun h : c = a => hb (h ▸ hc)
    · rw [List.filter_cons_of_neg (by simpa using fun h : b = a => hb (h ▸ ha)), ih hm ha]

/-- One more gate of a list of commuting gates. -/
theorem gprod_filter_insert {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {G : α → Gate V q} {m : List α}
    (hn : m.Nodup) (hc : m.Pairwise fun i j => Commute (G i).op (G j).op) {P P' : α → Bool} {a : α}
    (ha : a ∈ m) (hP : P a = false) (hP' : ∀ b, P' b = true ↔ P b = true ∨ b = a) :
    gprod ((m.filter P').map G) = (G a).op * gprod ((m.filter P).map G) := by
  classical
  rw [gprod_eq_filter_mul_filter (fun b => decide (b = a)) G (m.filter P')
    ((hc.filter _).imp fun h _ _ => h), List.filter_filter, List.filter_filter]
  have e1 : m.filter (fun b => decide (b = a) && P' b) = [a] := by
    rw [← filter_eq_singleton hn ha]
    refine List.filter_congr fun b _ => ?_
    by_cases hb : b = a
    · have := (hP' b).mpr (Or.inr hb)
      simp [hb, hb ▸ this]
    · simp [hb]
  have e2 : m.filter (fun b => !decide (b = a) && P' b) = m.filter P := by
    refine List.filter_congr fun b _ => ?_
    by_cases hb : b = a
    · subst hb; simp [hP]
    · have h1 := hP' b
      simp only [hb, or_false] at h1
      simp only [hb, decide_false, Bool.not_false, Bool.true_and]
      exact Bool.eq_iff_iff.mpr h1
  rw [e1, e2, List.map_singleton, gprod_singleton]

theorem length_filter_lt_succ (f : α → ℕ) (j : ℕ) (m : List α) :
    (m.filter fun a => decide (f a < j + 1)).length =
      (m.filter fun a => decide (f a < j)).length + (m.filter fun a => decide (f a = j)).length := by
  induction m with
  | nil => rfl
  | cons a m ih =>
    simp only [List.filter_cons, decide_eq_true_eq]
    rcases lt_trichotomy (f a) j with h | h | h
    · rw [if_pos (by omega), if_pos h, if_neg (by omega), List.length_cons, List.length_cons, ih]
      omega
    · rw [if_pos (by omega), if_neg (by omega), if_pos h, List.length_cons, List.length_cons, ih]
      omega
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), ih]

end Lists

/-! ### Preparation from a product word -/

section Prepares
variable {L q : ℕ} [NeZero L] {w : Word (Site L) q} {l l' : List (Gate (Site L) q)} {D D' : ℕ}
  {ε ε' : ℝ}

/-- A circuit of depth `D` maps the word `w` to a unit multiple of the unit vector of the list `l`, up to the
error `ε`. -/
def Prepares (w : Word (Site L) q) (l : List (Gate (Site L) q)) (D : ℕ) (ε : ℝ) : Prop :=
  ∃ U : Op (Site L) q, DepthOn univ D U ∧ ∃ θ : ℂ, ‖θ‖ = 1 ∧
    vnorm (U *ᵥ Pi.single w 1 - θ • gateVec w l) ≤ ε

theorem Prepares.nil (w : Word (Site L) q) : Prepares w [] 0 0 :=
  ⟨1, .one _ _, 1, norm_one, by rw [one_mulVec, one_smul, gateVec_nil, sub_self, vnorm_zero]⟩

theorem Prepares.mono (h : Prepares w l D ε) (hD : D ≤ D') (hε : ε ≤ ε') : Prepares w l D' ε' := by
  obtain ⟨U, hU, θ, hθ, h1⟩ := h
  exact ⟨U, hU.mono_depth hD, θ, hθ, h1.trans hε⟩

theorem Prepares.step (h : Prepares w l D ε) {Λ : Finset (Site L)} (h' : ∃ U : Op (Site L) q, DepthOn Λ D' U ∧
    ∃ θ : ℂ, ‖θ‖ = 1 ∧ vnorm (U *ᵥ gateVec w l - θ • gateVec w l') ≤ ε') :
    Prepares w l' (D + D') (ε + ε') := by
  obtain ⟨U, hU, θ, hθ, h1⟩ := h
  obtain ⟨V, hV, θ', hθ', h2⟩ := h'
  refine ⟨V * U, ((hV.mono_region (subset_univ Λ)).mul hU).mono_depth (by omega), θ * θ',
    by rw [norm_mul, hθ, hθ', one_mul], ?_⟩
  have e1 : vnorm ((V * U) *ᵥ Pi.single w 1 - V *ᵥ (θ • gateVec w l)) ≤ ε := by
    rwa [← mulVec_mulVec, ← mulVec_sub, vnorm_unitary_mulVec hV.unitary]
  have e2 : vnorm (V *ᵥ (θ • gateVec w l) - (θ * θ') • gateVec w l') ≤ ε' := by
    rwa [mulVec_smul, ← smul_smul, ← smul_sub, vnorm_smul, hθ, one_mul]
  exact (vnorm_sub_le_add _ _ _).trans (add_le_add e1 e2)

/-- Scalar factors do not matter. -/
theorem Prepares.of_smul (h : Prepares w l D ε) {a : ℂ} (ha : a ≠ 0) (hl : gprod l' = a • gprod l) :
    Prepares w l' D ε := by
  obtain ⟨U, hU, θ, hθ, h1⟩ := h
  obtain ⟨ϑ, hϑ, h2⟩ := exists_gateVec_eq_phase (w := w) (inv_ne_zero ha)
    (show gprod l = a⁻¹ • gprod l' by rw [hl, smul_smul, inv_mul_cancel₀ ha, one_smul])
  exact ⟨U, hU, θ * ϑ, by rw [norm_mul, hθ, hϑ, one_mul], by rwa [← smul_smul, ← h2]⟩

end Prepares

/-! ### All rounds -/

section Layers
variable {L q : ℕ} [NeZero L] [NeZero q] {w : Word (Site L) q} {ρ X₁ Xd Xw X₂ T d₁ d₂ : ℕ} {ε₁ ε₂ κ : ℝ}

theorem Ready.nonneg {l : List (Gate (Site L) q)} (h : Ready w ρ X₁ Xd Xw X₂ T d₁ d₂ ε₁ ε₂ κ l) :
    0 ≤ ε₂ ∧ 0 ≤ κ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h1⟩ := h.work 0
  exact ⟨(vnorm_nonneg _).trans h1, (vnorm_nonneg _).trans (h.line 0 0 (supportedOn_zero _) (by simp))⟩

omit [NeZero q] in
/-- A disjoint layer has at most as many gates with nonempty support as there are sites. -/
theorem length_nonempty_le {m : List (Gate (Site L) q)} (hm : DisjointLayer m) :
    (m.filter fun g => decide g.supp.Nonempty).length ≤ L ^ 2 := by
  have h1 := length_le_card_of_pairwise_disjoint (S := Gate.supp) (Z := (univ : Finset (Site L)))
    (hm.filter fun g => decide g.supp.Nonempty) fun g hg => by
      rw [not_disjoint_iff_nonempty_inter, inter_univ]
      simpa using (List.mem_filter.mp hg).2
  refine h1.trans_eq ?_
  rw [card_univ, Fintype.card_prod, ZMod.card, sq]

/-- **One layer.** The layer consists of the gates of `m`, conjugated by the list `us`. They commute. The
gates of `m` have disjoint supports, so their anchors are different sites. There is one round for every
color of the anchors. Gates without support are scalars and need no update. -/
theorem Prepares.layer {F m us rest : List (Gate (Site L) q)}
    (hF : ∀ l : List (Gate (Site L) q), l.Sublist F → Ready w ρ X₁ Xd Xw X₂ T d₁ d₂ ε₁ ε₂ κ l)
    (hsub : (m.map (Gate.conj us) ++ rest).Sublist F) (hm : DisjointLayer m)
    (hsize : ∀ g ∈ m, (Gate.conj us g).size ≤ 1 / 4)
    (hsupp : ∀ g ∈ m, g.supp.Nonempty →
      (Gate.conj us g).supp ⊆ nbhd {BlockGrouping.anchor g.supp} ρ)
    (hε₁ : 0 ≤ ε₁) (hX : Xw ≤ X₂) {Kc : ℕ} {color : Site L → Fin Kc}
    (hcolor : ∀ a b, a ≠ b → color a = color b → Disjoint (nbhd {a} X₂) (nbhd {b} X₂)) {D : ℕ} {ε : ℝ}
    (h : Prepares w rest D ε) :
    Prepares w (m.map (Gate.conj us) ++ rest) (D + Kc * (2 * d₁ + 2 * d₂))
      (ε + (L : ℝ) ^ 2 * (4 * ε₁ + 4 * ε₂ + 10 * κ)) := by
  classical
  obtain ⟨hε₂, hκ⟩ := (hF [] (List.nil_sublist F)).nonneg
  have hδ : 0 ≤ 4 * ε₁ + 4 * ε₂ + 10 * κ := by linarith
  -- the gates with nonempty support, and their colors
  set G : Gate (Site L) q → Gate (Site L) q := Gate.conj us with hG
  set m' := m.filter fun g => decide g.supp.Nonempty with hm'
  set f : Gate (Site L) q → ℕ := fun g => (color (BlockGrouping.anchor g.supp) : ℕ) with hf
  have hmm : m'.Sublist m := List.filter_sublist
  have hne : ∀ g ∈ m', g.supp.Nonempty := fun g hg => by simpa using (List.mem_filter.mp hg).2
  have hd' : DisjointLayer m' := hm.sublist hmm
  have hanchor : ∀ g ∈ m', BlockGrouping.anchor g.supp ∈ g.supp := fun g hg => by
    rw [BlockGrouping.anchor, dif_pos (hne g hg)]
    exact (hne g hg).choose_spec
  have hdiff : m'.Pairwise fun g g' => BlockGrouping.anchor g.supp ≠ BlockGrouping.anchor g'.supp :=
    hd'.imp_of_mem fun {g g'} hg hg' hdis h => Finset.disjoint_left.mp hdis (hanchor g hg)
      (h ▸ hanchor g' hg')
  have hn : m'.Nodup := hdiff.imp fun {g g'} h (h' : g = g') => h (by rw [h'])
  have hc : m'.Pairwise fun g g' => Commute (G g).op (G g').op :=
    hd'.imp fun h => Gate.commute_conj (Gate.commute h) us
  have hstate : ∀ P : Gate (Site L) q → Bool, ((m'.filter P).map G ++ rest).Sublist F := fun P =>
    (((List.filter_sublist.trans hmm).map G).append (List.Sublist.refl rest)).trans hsub
  -- color by color
  have key : ∀ j ≤ Kc, Prepares w ((m'.filter fun g => decide (f g < j)).map G ++ rest)
      (D + j * (2 * d₁ + 2 * d₂)) (ε + (m'.filter fun g => decide (f g < j)).length *
        (4 * ε₁ + 4 * ε₂ + 10 * κ)) := by
    intro j
    induction j with
    | zero =>
      intro _
      have e : m'.filter (fun g => decide (f g < 0)) = [] := List.filter_eq_nil_iff.mpr (by simp)
      rw [e, List.map_nil, List.nil_append]
      exact h.mono (by omega) (by simp)
    | succ j ih =>
      intro hj
      set cs := m'.filter fun g => decide (f g = j) with hcs
      have hcsm : cs.Sublist m' := List.filter_sublist
      have hcol : ∀ g ∈ cs, f g = j := fun g hg => by simpa using (List.mem_filter.mp hg).2
      have hround := exists_round (w := w) (ρ := ρ) (X₁ := X₁) (Xd := Xd) (Xw := Xw) (X₂ := X₂) (T := T)
        (d₁ := d₁) (d₂ := d₂) (ε₁ := ε₁) (ε₂ := ε₂) (κ := κ) (cs := cs) (G := G)
        (x := fun g => BlockGrouping.anchor g.supp)
        (l := fun s => (m'.filter fun g => decide (f g < j ∨ g ∈ s)).map G ++ rest)
        (fun g s hs => ?_) (fun s _ => hF _ (hstate _)) hε₁ hX ?_
        (fun g hg => hsize g (hmm.subset (hcsm.subset hg)))
        fun g hg => hsupp g (hmm.subset (hcsm.subset hg)) (hne g (hcsm.subset hg))
      · have e0 : (m'.filter fun g => decide (f g < j ∨ g ∈ ([] : List (Gate (Site L) q)))) =
            m'.filter fun g => decide (f g < j) := List.filter_congr fun g _ => by simp
        have e1 : (m'.filter fun g => decide (f g < j ∨ g ∈ cs)) = m'.filter fun g => decide (f g < j + 1) :=
          List.filter_congr fun g hg => by
            rw [decide_eq_decide, hcs, List.mem_filter, decide_eq_true_eq]
            constructor
            · rintro (h1 | ⟨-, h1⟩) <;> omega
            · intro h1
              rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h2 | h2
              exacts [Or.inl h2, Or.inr ⟨hg, h2⟩]
        simp only [e0, e1] at hround
        obtain ⟨U, hU, hU'⟩ := hround
        refine ((ih (by omega)).step ⟨U, hU, hU'⟩).mono (le_of_eq (by ring)) (le_of_eq ?_)
        rw [length_filter_lt_succ f j m', ← hcs]
        push_cast
        ring
      · -- one more gate of the color `j`
        have hgcs : g ∈ cs := hs.subset List.mem_cons_self
        have hgs : g ∉ s := (List.nodup_cons.mp ((hn.sublist hcsm).sublist hs.sublist)).1
        dsimp only
        rw [gprod_append, gprod_append, gprod_filter_insert hn hc
          (P := fun g => decide (f g < j ∨ g ∈ s)) (hcsm.subset hgcs) ?_ fun b => ?_, Matrix.mul_assoc]
        · have h1 := hcol g hgcs
          simp [h1, hgs]
        · simp only [decide_eq_true_eq, List.mem_cons]
          tauto
      · refine (hdiff.sublist hcsm).imp_of_mem fun {g g'} hg hg' hgg => hcolor _ _ hgg ?_
        exact Fin.ext ((hcol g hg).trans (hcol g' hg').symm)
  -- after the last color only scalar gates are missing
  have hlast := key Kc le_rfl
  have e1 : m'.filter (fun g => decide (f g < Kc)) = m' :=
    List.filter_eq_self.mpr fun g _ => decide_eq_true (color (BlockGrouping.anchor g.supp)).2
  rw [e1] at hlast
  obtain ⟨a, ha, hsc⟩ := BlockEnsemble.gprod_eq_smul_filter (m.map G)
  have e2 : (m.map G).filter (fun g => decide g.supp.Nonempty) = m'.map G := by
    rw [List.filter_map, hm']
    refine congrArg _ (List.filter_congr fun g _ => ?_)
    rw [Function.comp_apply, decide_eq_decide, hG, Gate.conj_supp]
    refine ⟨fun h1 => ?_, fun h1 => h1.mono (subset_cone us g.supp)⟩
    by_contra h2
    rw [not_nonempty_iff_eq_empty.mp h2, cone_empty] at h1
    exact not_nonempty_empty h1
  rw [e2] at hsc
  refine (hlast.of_smul ha (l' := m.map G ++ rest) ?_).mono le_rfl ?_
  · rw [gprod_append, gprod_append, hsc, smul_mul_assoc]
  · have h1 : ((m'.length : ℕ) : ℝ) ≤ (L : ℝ) ^ 2 := by exact_mod_cast length_nonempty_le hm
    have := mul_le_mul_of_nonneg_right h1 hδ
    linarith

end Layers

end LocalUpdates

/-- The depth of the unitary frame, by exact synthesis of blocks of side `12 (1 + K M ℓ)`. -/
def frameDepth (q K M ℓ : ℕ) : ℕ := 3 * (144 * q ^ 2) ^ (12 * (1 + K * M * ℓ)) ^ 2

namespace LocalUpdates

/-! ### All layers, and the frame -/

section Framed
variable {V : Type*} [Fintype V] [DecidableEq V] {q ℓ : ℕ}

theorem framedGates_cons (p : ℕ × List (Gate V q)) (Ls : List (ℕ × List (Gate V q))) :
    ∃ m : List (Gate V q), m.Sublist p.2 ∧ (∀ g ∈ m, ¬ (p.1 = ℓ ∧ g.IsUnitary)) ∧
      framedGates ℓ (p :: Ls) =
        m.map (Gate.conj (LocalProjection.frameGates ℓ Ls)) ++ framedGates ℓ Ls := by
  classical
  refine ⟨_, List.filter_sublist, fun g hg => ?_, by
    rw [framedGates, LocalProjection.framedLayers, List.map_cons, List.flatten_cons, framedGates]⟩
  have h1 := (List.mem_filter.mp hg).2
  rwa [Bool.not_eq_true', decide_eq_false_iff_not] at h1

theorem framedGates_suffix {Ls Ls' : List (ℕ × List (Gate V q))} (h : Ls' <:+ Ls) :
    (framedGates ℓ Ls').Sublist (framedGates ℓ Ls) := by
  induction Ls with
  | nil => rw [List.suffix_nil.mp h]
  | cons p Ls ih =>
    rcases List.suffix_cons_iff.mp h with rfl | h
    · exact List.Sublist.refl _
    · obtain ⟨m, -, -, e⟩ := framedGates_cons (ℓ := ℓ) p Ls
      rw [e]
      exact (ih h).trans (List.sublist_append_right _ _)

end Framed

section Branch
variable {L q : ℕ} [NeZero L] {w : Word (Site L) q} {K M ℓ X₀ : ℕ} {c : ℝ}
  {Ls : List (ℕ × List (Gate (Site L) q))}

/-- `e^{-c r log r}` decreases. -/
theorem exp_size_anti (hc : 0 ≤ c) (hℓ : 1 ≤ ℓ) {r : ℕ} (hr : ℓ ≤ r) :
    Real.exp (-(c * (r * Real.log r))) ≤ Real.exp (-(c * (ℓ * Real.log ℓ))) := by
  have h1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have h2 : (ℓ : ℝ) ≤ r := by exact_mod_cast hr
  have h3 : (ℓ : ℝ) * Real.log ℓ ≤ r * Real.log r :=
    mul_le_mul h2 (Real.log_le_log (by linarith) h2) (Real.log_nonneg h1) (by linarith)
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left h3 hc))

/-- **All layers.** The unit vector of the framed list is prepared from the word `w`, layer by layer. -/
theorem prepares_framed [NeZero q] {ρ X₁ Xd Xw X₂ T d₁ d₂ : ℕ} {ε₁ ε₂ κ : ℝ}
    (h : PreparationList Site.dist K M ℓ c Ls) (hc : 0 ≤ c) (hℓ : 1 ≤ ℓ)
    (hsmall : Real.exp (-(c * (ℓ * Real.log ℓ))) ≤ 1 / 4) (hlen : ∀ p ∈ Ls, p.1 ≤ X₀)
    (hρ : K * X₀ + K * M * ℓ ≤ ρ) (hε₁ : 0 ≤ ε₁) (hX : Xw ≤ X₂)
    (hready : ∀ l : List (Gate (Site L) q), l.Sublist (framedGates ℓ Ls) →
      Ready w ρ X₁ Xd Xw X₂ T d₁ d₂ ε₁ ε₂ κ l) :
    Prepares w (framedGates ℓ Ls) (Ls.length * ((4 * X₂ + 1) ^ 2 * (2 * d₁ + 2 * d₂)))
      (Ls.length * ((L : ℝ) ^ 2 * (4 * ε₁ + 4 * ε₂ + 10 * κ))) := by
  obtain ⟨color, hcolor⟩ := exists_site_coloring L X₂
  suffices key : ∀ Ls' : List (ℕ × List (Gate (Site L) q)), Ls' <:+ Ls →
      Prepares w (framedGates ℓ Ls') (Ls'.length * ((4 * X₂ + 1) ^ 2 * (2 * d₁ + 2 * d₂)))
        (Ls'.length * ((L : ℝ) ^ 2 * (4 * ε₁ + 4 * ε₂ + 10 * κ))) from key Ls List.suffix_rfl
  intro Ls'
  induction Ls' with
  | nil => exact fun _ => (Prepares.nil w).mono (Nat.zero_le _) (by simp)
  | cons p Ls' ih =>
    intro hs
    have hs' : Ls' <:+ Ls := (List.suffix_cons p Ls').trans hs
    have hp : p ∈ Ls := hs.subset List.mem_cons_self
    have hsub := framedGates_suffix (ℓ := ℓ) hs
    obtain ⟨m, hm, hweak, e⟩ := framedGates_cons (ℓ := ℓ) p Ls'
    rw [e] at hsub ⊢
    have h1 := (ih hs').layer hready hsub ((h.disjoint p hp).sublist hm) (fun g hg => ?_)
      (fun g hg hne y hy => ?_) hε₁ hX hcolor
    · refine h1.mono (le_of_eq ?_) (le_of_eq ?_)
      · rw [List.length_cons]; ring
      · rw [List.length_cons]; push_cast; ring
    · rw [Gate.size_conj_of_isUnitary fun g' hg' => LocalProjection.isUnitary_of_mem_frameGates hg']
      refine ((h.gates p hp g (hm.subset hg)).resolve_left (hweak g hg)).trans ?_
      exact (exp_size_anti hc hℓ (h.le_len p hp)).trans hsmall
    · -- the cone of the frame
      obtain ⟨z, hz, h2⟩ := LocalProjection.exists_dist_le_of_mem_cone Site.isDist h hs'.sublist hy
      have h3 : Site.dist (BlockGrouping.anchor g.supp) z ≤ K * p.1 :=
        BlockGrouping.dist_anchor_le (h.diam p hp g (hm.subset hg)) hz
      have h4 : K * p.1 ≤ K * X₀ := Nat.mul_le_mul_left K (hlen p hp)
      have h5 := Site.dist_triangle (BlockGrouping.anchor g.supp) z y
      exact mem_nbhd_singleton.mpr (by omega)

/-- **The unitary frame** is a product of blocks, which are synthesized exactly. -/
theorem hasDepth_frameGates [NeZero q] (h : PreparationList Site.dist K M ℓ c Ls) :
    HasDepth (frameDepth q K M ℓ) (gprod (LocalProjection.frameGates ℓ Ls)) := by
  classical
  have hq : 0 < q := NeZero.pos q
  set ds := Ls.map fun p => if p.1 ≤ ℓ then K * p.1 else 0 with hds
  have hsum : ds.sum ≤ K * M * ℓ := by
    rw [hds, LocalProjection.sum_radii_eq, mul_assoc]
    exact Nat.mul_le_mul_left K (h.sum_len ℓ le_rfl)
  have hlay : List.Forall₂ (fun (U : Op (Site L) q) r => IsBlockLayer r U)
      ((Ls.map fun p => p.2.filter fun g => decide (p.1 = ℓ ∧ g.IsUnitary)).map gprod) ds := by
    rw [hds, List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro p hp
    refine BlockEnsemble.isBlockLayer_gprod ((h.disjoint p hp).filter _) (fun g hg => ?_) fun g hg => ?_
    · obtain ⟨hg1, hg2⟩ := List.mem_filter.mp hg
      have hg3 : p.1 = ℓ ∧ g.IsUnitary := by simpa using hg2
      rw [if_pos hg3.1.le]
      exact h.diam p hp g hg1
    · have hg3 : p.1 = ℓ ∧ g.IsUnitary := by simpa using (List.mem_filter.mp hg).2
      exact hg3.2
  have h1 := hasDepth_of_blockLayers hq hlay
  rw [← gprod_flatten] at h1
  refine ((depthOn_univ.mpr h1).mono_depth ?_).hasDepth
  refine Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_left ?_ 2))
  exact Nat.mul_le_mul_left 12 (Nat.add_le_add_left hsum 1)

/-- The unitary frame acts on the unit vector of the framed list. -/
theorem gateVec_eq_frame_mulVec (h : ∀ p ∈ Ls, DisjointLayer p.2) (w : Word (Site L) q) :
    gateVec w (Ls.map Prod.snd).flatten =
      gprod (LocalProjection.frameGates ℓ Ls) *ᵥ gateVec w (framedGates ℓ Ls) := by
  have hU : gprod (LocalProjection.frameGates ℓ Ls) ∈ unitary (Op (Site L) q) :=
    gprod_mem_unitary fun g hg => LocalProjection.isUnitary_of_mem_frameGates hg
  rw [gateVec, LocalProjection.gprod_eq_frame_mul (ℓ := ℓ) h, gprod_append, ← mulVec_mulVec, normalize,
    vnorm_unitary_mulVec hU, ← mulVec_smul]
  rfl

end Branch

end LocalUpdates

/-! ### One branch -/

/-- The accuracy of the localized projections for gates within `ρ` of the center of an update, if the rows
are kept up to the distance `ρ + r`, Lemma 38. -/
def lineError (c₂ : ℝ) (ρ r ℓ : ℕ) : ℝ :=
  (2 + 64 * (2 * ρ + 1) ^ 2) * Real.exp (-(c₂ * (r * Real.log ℓ)))

/-- **Preparation of a branch vector by local updates.** The constants `K`, `M`, `c` of a preparation list
determine a length `ℓ₀` and a rate `c₂ > 0`. Let `Ls` be such a list with first length `ℓ ≥ ℓ₀` and with
no length above `X₀`, and let `w` be a word. Write `ρ = K X₀ + K M ℓ` for the radius of the gates in the
frame of the unitary gates. Assume that all sublists of the framed list have circuits for the phases (H1)
and work space (H2), with rows up to the distance `X₁ ≥ ρ + r`, data up to the distance
`Xd ≥ X₁ + coneConst K M * X₀`, and circuits up to the distance `X₂`. Then a circuit of depth

`(number of layers) * (4 X₂ + 1)² * (2 d₁ + 2 d₂) + frameDepth q K M ℓ`

maps the word `w` to a unit multiple of the unit vector in the direction of the product of all gates of `Ls`
applied to `|w⟩`, up to the error `(number of layers) * L² * (4 ε₁ + 4 ε₂ + 10 lineError c₂ ρ r ℓ)`. Here
`d₁`, `ε₁` are the depth and the error in (H1), and `d₂`, `ε₂` those in (H2). One update has the depth
`2 d₁ + 2 d₂`. There are `(4 X₂ + 1)²` colors, and `L²` bounds the number of gates in a layer. -/
theorem exists_branch_circuit (K M : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ (ℓ₀ : ℕ) (c₂ : ℝ), 1 ≤ ℓ₀ ∧ 0 < c₂ ∧
    ∀ {L q ℓ X₀ r X₁ Xd Xw X₂ T d₁ d₂ : ℕ} [NeZero L] [NeZero q] {ε₁ ε₂ : ℝ}
      {Ls : List (ℕ × List (Gate (Site L) q))} (w : Word (Site L) q), ℓ₀ ≤ ℓ → ℓ ≤ X₀ →
      PreparationList Site.dist K M ℓ c Ls → (∀ p ∈ Ls, p.1 ≤ X₀) →
      K * X₀ + K * M * ℓ + r ≤ X₁ → X₁ + coneConst K M * X₀ ≤ Xd → Xw ≤ X₂ → 0 ≤ ε₁ →
      (∀ l : List (Gate (Site L) q), l.Sublist (framedGates ℓ Ls) →
        PhaseCircuits w X₁ Xd Xw X₂ T d₁ ε₁ l) →
      (∀ l : List (Gate (Site L) q), l.Sublist (framedGates ℓ Ls) → WorkSpace w Xd Xw T d₂ ε₂ l) →
      ∃ U : Op (Site L) q,
        HasDepth (Ls.length * ((4 * X₂ + 1) ^ 2 * (2 * d₁ + 2 * d₂)) + frameDepth q K M ℓ) U ∧
        ∃ θ : ℂ, ‖θ‖ = 1 ∧ vnorm (U *ᵥ Pi.single w 1 - θ • gateVec w (Ls.map Prod.snd).flatten) ≤
          Ls.length * ((L : ℝ) ^ 2 *
            (4 * ε₁ + 4 * ε₂ + 10 * lineError c₂ (K * X₀ + K * M * ℓ) r ℓ)) := by
  obtain ⟨ℓ₁, c₂, h1, h2, h3⟩ := exists_line_projection_framed K M hc
  refine ⟨max ℓ₁ (max 3 ⌈2 / c⌉₊), c₂, h1.trans (le_max_left _ _), h2, ?_⟩
  intro L q ℓ X₀ r X₁ Xd Xw X₂ T d₁ d₂ _ _ ε₁ ε₂ Ls w hℓ hℓX h hlen hX₁ hXd hX hε₁ hphase hwork
  have hℓ1 : ℓ₁ ≤ ℓ := (le_max_left _ _).trans hℓ
  have hℓ3 : 3 ≤ ℓ := ((le_max_left _ _).trans (le_max_right _ _)).trans hℓ
  have hℓc : 2 / c ≤ ℓ := (Nat.le_ceil _).trans
    (by exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hℓ)
  -- the gates of the first length are weak
  have hsmall : Real.exp (-(c * (ℓ * Real.log ℓ))) ≤ 1 / 4 := by
    have h4 : 1 ≤ Real.log ℓ := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      have : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ3
      linarith [Real.exp_one_lt_d9]
    have h5 : 2 ≤ c * ℓ := by rwa [div_le_iff₀' hc] at hℓc
    have h6 : (2 : ℝ) ≤ c * (ℓ * Real.log ℓ) := by nlinarith
    have h7 : (4 : ℝ) ≤ Real.exp 2 := by
      have h8 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.add_one_le_exp (1 : ℝ)]
    calc Real.exp (-(c * (ℓ * Real.log ℓ))) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (neg_le_neg h6)
      _ = (Real.exp 2)⁻¹ := Real.exp_neg 2
      _ ≤ 1 / 4 := by rw [one_div]; exact inv_anti₀ (by norm_num) h7
  set ρ := K * X₀ + K * M * ℓ with hρ
  have hready : ∀ l : List (Gate (Site L) q), l.Sublist (framedGates ℓ Ls) →
      Ready w ρ X₁ Xd Xw X₂ T d₁ d₂ ε₁ ε₂ (lineError c₂ ρ r ℓ) l := fun l hl => by
    refine ⟨fun x A hA hA1 => ?_, fun x => ?_, hphase l hl, hwork l hl⟩
    · refine ((h3 hℓ1 h hl w (nbhd {x} X₁)).1 (nbhd {x} ρ) (r := r) hA hA1 fun i hi y hy => ?_).trans ?_
      · rw [mem_nbhd_singleton] at hi hy
        have := Site.dist_triangle x y i
        omega
      · refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have h4 : (#(nbhd {x} ρ) : ℝ) ≤ (2 * ρ + 1) ^ 2 := by exact_mod_cast card_nbhd_singleton_le x ρ
        linarith
    · refine ((h3 hℓ1 h hl w (nbhd {x} X₁)).2 X₀ hℓX hlen).mono ?_
      rw [nbhd_nbhd]
      exact nbhd_mono Subset.rfl hXd
  obtain ⟨U, hU, θ, hθ, h4⟩ := prepares_framed h hc.le (by omega) hsmall hlen le_rfl hε₁ hX hready
  have hF := depthOn_univ.mpr (hasDepth_frameGates h)
  refine ⟨gprod (LocalProjection.frameGates ℓ Ls) * U, ((hF.mul hU).mono_depth (by omega)).hasDepth,
    θ, hθ, ?_⟩
  rw [gateVec_eq_frame_mulVec (ℓ := ℓ) h.disjoint, ← mulVec_mulVec, ← mulVec_smul, ← mulVec_sub,
    vnorm_unitary_mulVec hF.unitary]
  exact h4

/-! ### Ways to verify the two hypotheses -/

namespace LocalUpdates

section Squares
variable {L : ℕ} [NeZero L]

/-- A square about the site `x` between two balls. -/
theorem exists_box_around (x : Site L) (r : ℕ) : ∃ a b : ZMod L,
    nbhd {x} r ⊆ box a b (2 * r + 1) (2 * r + 1) ∧ box a b (2 * r + 1) (2 * r + 1) ⊆ nbhd {x} (2 * r) := by
  have hbox : ∀ y : Site L, y ∈ box x.1 x.2 1 1 ↔ y = x := fun y => by
    rw [mem_box]
    constructor
    · rintro ⟨i, hi, j, hj, rfl⟩
      obtain rfl : i = 0 := by omega
      obtain rfl : j = 0 := by omega
      simp
    · rintro rfl
      exact ⟨0, one_pos, 0, one_pos, by simp⟩
  have key : ∀ z : Site L, z ∈ box (x.1 - (r : ZMod L)) (x.2 - (r : ZMod L)) (2 * r + 1) (2 * r + 1) ↔
      supDist z x ≤ r := fun z => by
    rw [add_comm (2 * r) 1, mem_box_enlarge one_pos one_pos]
    exact ⟨fun ⟨y, hy, h⟩ => (hbox y).mp hy ▸ h, fun h => ⟨x, (hbox x).mpr rfl, h⟩⟩
  refine ⟨_, _, fun z hz => (key z).mpr ?_, fun z hz => ?_⟩
  · rw [mem_nbhd_singleton, Site.dist_comm] at hz
    exact (supDist_le_dist z x).trans hz
  · have h := (key z).mp hz
    have h1 : cyc (z.1 - x.1) ≤ supDist z x := le_max_left _ _
    have h2 : cyc (z.2 - x.2) ≤ supDist z x := le_max_right _ _
    rw [mem_nbhd_singleton, Site.dist_comm, Site.dist]
    omega

/-- A square of side `N` beside the ball of radius `r` about `x`, if the torus is large enough. -/
theorem exists_box_beside (x : Site L) {r N : ℕ} (hL : N + 2 * r + 1 ≤ L) : ∃ a b : ZMod L,
    box a b N N ⊆ nbhd {x} (r + 2 * N) ∧ Disjoint (nbhd {x} r) (box a b N N) := by
  refine ⟨x.1 + ((r + 1 : ℕ) : ZMod L), x.2, fun y hy => ?_, Finset.disjoint_left.mpr fun y hy hy' => ?_⟩
  · obtain ⟨i, hi, j, hj, rfl⟩ := mem_box.mp hy
    rw [mem_nbhd_singleton, Site.dist_comm, Site.dist]
    have e1 : x.1 + ((r + 1 : ℕ) : ZMod L) + (i : ZMod L) - x.1 = ((r + 1 + i : ℕ) : ZMod L) := by
      push_cast; ring
    have e2 : x.2 + (j : ZMod L) - x.2 = (j : ZMod L) := by ring
    dsimp only
    rw [e1, e2]
    have h1 := cyc_natCast_le (L := L) (r + 1 + i)
    have h2 := cyc_natCast_le (L := L) j
    omega
  · obtain ⟨i, hi, j, hj, rfl⟩ := mem_box.mp hy'
    rw [mem_nbhd_singleton, Site.dist_comm] at hy
    have h1 := (Site.cyc_fst_le _ _).trans hy
    have e1 : x.1 + ((r + 1 : ℕ) : ZMod L) + (i : ZMod L) - x.1 = ((r + 1 + i : ℕ) : ZMod L) := by
      push_cast; ring
    dsimp only at h1
    rw [e1, cyc_eq_min, ZMod.val_natCast_of_lt (by omega)] at h1
    omega

end Squares

end LocalUpdates

section Verify
variable {L q : ℕ} [NeZero L] [NeZero q] {w : Word (Site L) q} {l : List (Gate (Site L) q)}
  {X₁ Xd Xw X₂ N T d : ℕ} {ε κ : ℝ}

/-- **(H2) from circuits that make prescribed sites blank.** Suppose that for every square of side `N` and
every set `A` of at most `κ N²` of its sites a circuit of depth `d` in the square makes `A` blank on the unit
vector of `l`: the component of the output that fails the test `letterProj A 0` has norm at most `ε`. This is
the form of Lemma 46. Then there is work space with any number `T ≤ min (κ N²) N²` of sites, in squares
beside the data. -/
theorem workSpace_of_blank_circuits (hL : N + 2 * Xd + 1 ≤ L) (hXw : Xd + 2 * N ≤ Xw)
    (hT : (T : ℝ) ≤ κ * (N : ℝ) ^ 2) (hTN : T ≤ N ^ 2)
    (h : ∀ (a b : ZMod L), ∀ A ⊆ box a b N N, (#A : ℝ) ≤ κ * (N : ℝ) ^ 2 →
      ∃ U : Op (Site L) q, DepthOn (box a b N N) d U ∧
        vnorm ((1 - letterProj A 0) *ᵥ (U *ᵥ gateVec w l)) ≤ ε) :
    WorkSpace w Xd Xw T d ε l := fun x => by
  obtain ⟨a, b, h1, h2⟩ := exists_box_beside x hL
  have hNL : N ≤ L := by omega
  obtain ⟨A, hA, hAT⟩ := exists_subset_card_eq (s := box a b N N) (n := T)
    (by rw [card_box hNL hNL, ← sq]; exact hTN)
  obtain ⟨U, hU, hU'⟩ := h a b A hA (by rwa [hAT])
  refine ⟨box a b N N, A, U, letterProj A 0 *ᵥ (U *ᵥ gateVec w l),
    h1.trans (nbhd_mono Subset.rfl hXw), h2, hA, hAT, hU, fun v hv y hy => ?_, ?_⟩
  · rw [letterProj, mulVec_diagonal] at hv
    by_contra hy0
    exact hv (by rw [if_neg fun h3 : AgreeOn A v 0 => hy0 (h3 y hy), zero_mul])
  · rwa [sub_mulVec, one_mulVec] at hU'

/-- Without borrowed sites (H2) holds trivially. -/
theorem workSpace_zero (w : Word (Site L) q) (l : List (Gate (Site L) q)) (Xd Xw : ℕ) :
    WorkSpace w Xd Xw 0 0 0 l := fun x =>
  ⟨∅, ∅, 1, gateVec w l, empty_subset _, disjoint_empty_right _, Subset.rfl, card_empty, .one _ _,
    fun _ _ y hy => absurd hy (notMem_empty y), by rw [one_mulVec, sub_self, vnorm_zero]⟩

/-- **(H1) by exact synthesis.** If the projections act on the balls of radius `Xd`, the phases have circuits
without error on squares of side `2 Xd + 1`, of depth `(144 q²)^((2 Xd + 1)²)`. The sites of `A` are not used.
With `workSpace_zero` this satisfies (H1) and (H2) together. -/
theorem phaseCircuits_of_synthesis (hs : ∀ x : Site L, SupportedOn (nbhd {x} Xd)
      (rowProj (gateRow l w) (nbhd {x} X₁))) (hL : 2 * Xd + 1 ≤ L) (hX : 2 * Xd ≤ X₂) :
    PhaseCircuits w X₁ Xd Xw X₂ T ((144 * q ^ 2) ^ (2 * Xd + 1) ^ 2) 0 l := fun x z hz _ _ _ _ => by
  obtain ⟨a, b, h1, h2⟩ := exists_box_around x Xd
  refine ⟨phase (rowProj (gateRow l w) (nbhd {x} X₁)) z, ?_, fun ψ _ => by
    rw [sub_self, vnorm_zero, zero_mul]⟩
  have h3 := depthOn_of_supportedOn_box hL hL (Nat.succ_pos _) (Nat.succ_pos _)
    (phase_mem_unitary (rowProj_isProj _ _) hz) ((supportedOn_phase (hs x) z).mono h1)
  rw [← sq] at h3
  exact h3.mono_region (h2.trans (nbhd_mono Subset.rfl hX))

end Verify

end GibbsDepth
