import LocalExpectations.CutBoxes
import LocalExpectations.BiasBound
import LocalExpectations.Statement
import GibbsDepth.Routing

/-!
# Localizing a filtered operator on the copy (Lemma 8, Section 6.2)

The labels of the measurement are read off a copy of the system. The copy sees an operator `D` of the system
only after a rotation by a unitary `U`, as `U D U†`. This file splits every filtered operator of Section 6
into parts `D_j`, such that `U D_j U†` acts in a ball of radius `ℓ_j` and both norms (48) of `D_j` are at most
`e^{-c ℓ_j log ℓ_j}`. This decay is faster than the cost `e^{C ℓ}` of a box with sides `ℓ` in Lemma 6
(`exists_sum_radius_le`).

**The unitary.** `frame G H = (G.Uamp H 0)† * G.Uamp H G.p`. By `root_mul_frame`,

  `e^{-K/2} U† = (small corrections) * G.tiltAmp H`,

and the two passes of cuts, with the measurement, act on the right side of the oriented amplitude
`G.tiltAmp H`. In the paper `U` is the second factor alone. The first factor is a product of layers of gates
of diameter `O(s)`, which the paper counts as a part of the measurement.

**The result.**
* `exists_localizedJump`: the filtered jumps `A_v` of Eq. (8), for every local Hermitian `A` with `‖A‖ ≤ 1`,
  in particular for the Pauli matrices (`exists_localizedJump_pauliAt`). The structure `LocalizedJump` states
  the conclusion.
* `exists_localizedTerm`: the filtered energy terms of Eq. (47), with the structure `LocalizedTerm`. The
  filtered terms sum to `K` (`sum_energyPart_term`).

The sum runs over the levels `j = 0, …, G.p` of the scales, and not over all integer radii `ℓ ≥ ℓ₀` as in the
paper. The radius of level `j` is `ℓ_j = partRadius G j = 2600 * G.side j`, and `ℓ_0 = O(s)` takes the role of
`ℓ₀`. The constants depend only on the range and on the ratio `G.M` of the lengths. The bound `b` of the
interaction enters through the condition `log s ≥ C₀ (1 + b)`.

**Proof.** CutBoxes.lean contains the exact identities and reduces the claim to filters for the terms in boxes
of comparable size. FilterLocality.lean compares two filters if the real-time evolutions are close. Here we
prove by a Lieb-Robinson bound that the evolutions for the terms in a box and in the ball of radius `r_j` are
close up to the time `r_j^{3/4}` (`near_ball`), and that all errors are small (`numbers`).
-/

noncomputable section
open Matrix Finset GibbsDepth GibbsDepth.Restoration
open scoped Matrix.Norms.L2Operator

namespace LocalExpectations

/-! ### The rotation of the copy -/

section Frame
variable {L r₀ : ℕ} [NeZero L] (G : Scales L r₀) {q : ℕ} {b : ℝ} (H : Interaction L q r₀ b)

/-- **The unitary `U` of the measurement.** The matrix `e^(-K/2) U†` is the oriented amplitude `G.tiltAmp H`
up to corrections on the left, see `root_mul_frame`. The two passes of cuts act on the right side of
`G.tiltAmp H`, and the labels are measured there. -/
def frame : Op (Site L) q := (G.Uamp H 0)ᴴ * G.Uamp H G.p

omit [NeZero L] in
/-- **The radius `ℓ_j`** of the ball in which the part of level `j` acts after the rotation. -/
def partRadius (j : ℕ) : ℕ := 2600 * G.side j

theorem frame_mem_unitary : frame G H ∈ unitary (Op (Site L) q) :=
  mul_mem (Unitary.star_mem (G.Uamp_mem_unitary H 0)) (G.Uamp_mem_unitary H G.p)

end Frame

/-- **The amplitude `e^(-K/2) U†`** is the oriented amplitude, multiplied from the left by two lists of small
corrections from GibbsDepth: those of the comparison levels (`G.transfer`, Proposition 5 there), and those
of the oriented base (`G.physLayers`, Lemma 13 there). -/
theorem root_mul_frame (r₀ M : ℕ) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ {L q : ℕ} [NeZero L] {b : ℝ}
    (H : Interaction L q r₀ b) (G : Scales L r₀), G.M = M → C₀ * (1 + b) ≤ Real.log G.s →
      GibbsDepth.gibbsRoot H.energy * (frame G H)ᴴ =
        G.transfer H G.p * gprod (G.physLayers H 0).flatten * G.tiltAmp H := by
  obtain ⟨C₀, C, c, hC₀, -, h⟩ := oriented_base r₀ M
  refine ⟨C₀, hC₀, fun {L q} _ {b} H G hM hs => ?_⟩
  obtain ⟨-, -, h₁, -⟩ := h H G hM hs
  have h₂ := congrArg conjTranspose (G.exact_relation H)
  rw [conjTranspose_mul, conjTranspose_mul, G.cellRoot_isHermitian,
    gibbsRoot_isHermitian (energy_isHermitian H)] at h₂
  rw [frame, conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc, h₂,
    G.conjTranspose_Vamp H le_rfl, Matrix.mul_assoc _ _ (G.tiltAmp H), ← h₁]
  simp only [Matrix.mul_assoc]

namespace LocalFilter

/-! ### The factorial tail up to the time `r^(3/4)` -/

/-- The rate of the tail. -/
def lrRate (r₀ : ℕ) : ℝ := 1 / (48 * (r₀ + 1))

/-- The threshold of the tail. -/
def lrThreshold (r₀ : ℕ) : ℝ :=
  48 * Real.exp 1 * (2 * r₀ + 1) ^ 2 * (r₀ + 1) + 4 * (2 * r₀ + 1) ^ 2 / lrRate r₀ + 1

theorem lrRate_pos (r₀ : ℕ) : 0 < lrRate r₀ := by unfold lrRate; positivity

theorem one_le_lrThreshold (r₀ : ℕ) : 1 ≤ lrThreshold r₀ := by
  have := lrRate_pos r₀
  have h : 0 ≤ 48 * Real.exp 1 * (2 * (r₀ : ℝ) + 1) ^ 2 * (r₀ + 1) + 4 * (2 * r₀ + 1) ^ 2 / lrRate r₀ := by
    positivity
  unfold lrThreshold
  linarith

/-- **The factorial wins up to the time `r^(3/4)`.** The Gaussian filters need times beyond `(r log r)^(1/2)`.
-/
theorem factorial_tail {r₀ m : ℕ} {b r t : ℝ} (hb : 0 ≤ b) (hr : 0 < r)
    (h : lrThreshold r₀ * (1 + b) ≤ Real.log r) (hm : r ≤ 3 * (r₀ + 1) * (m + 1)) (ht : t ^ 2 ≤ r * √r) :
    (2 * r₀ + 1) ^ 2 * ((2 * (2 * r₀ + 1) ^ 2 * b * |t|) ^ (m + 2) / (m + 2).factorial *
      Real.exp (2 * (2 * r₀ + 1) ^ 2 * b * |t|)) ≤ Real.exp (-lrRate r₀ * (r * Real.log r)) := by
  set c := lrRate r₀ with hc
  have hc0 : 0 < c := lrRate_pos r₀
  set d : ℝ := (2 * r₀ + 1) ^ 2 with hd
  have hd0 : 0 < d := by positivity
  set ρ : ℝ := 3 * (r₀ + 1) with hρ
  have hρ0 : 0 < ρ := by positivity
  set C₀ := lrThreshold r₀ with hC₀
  have hC : 1 ≤ C₀ := one_le_lrThreshold r₀
  have hK0 : 0 ≤ 48 * Real.exp 1 * d * (r₀ + 1) := by positivity
  have hdc : 0 ≤ 4 * d / c := by positivity
  have hC2 : 16 * Real.exp 1 * d * ρ + 4 * d / c ≤ C₀ := by
    rw [hC₀, lrThreshold, hρ]
    have : 16 * Real.exp 1 * d * (3 * (r₀ + 1)) = 48 * Real.exp 1 * (2 * r₀ + 1) ^ 2 * (r₀ + 1) := by
      rw [hd]; ring
    linarith
  have hC3 : 2 * d ≤ c / 2 * C₀ := by
    calc 2 * d = c / 2 * (4 * d / c) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [Real.exp_pos 1]) (by positivity)
  set l := Real.log r with hl
  have hε : 0 ≤ c / 2 := by positivity
  have t₁ := (le_mul_log hC hb hr h hε (K := d) (by linarith)).1
  have t₂ := (le_mul_log hC hb hr h hε (K := 2 * d) hC3).2.2.1
  rw [← hl] at t₁ t₂
  have hl1 : 1 ≤ l := hC.trans (le_trans (by nlinarith) h)
  have hr1 : 1 ≤ r := by
    have := Real.log_le_sub_one_of_pos hr
    linarith
  have hT : |t| ≤ Real.exp (3 * l / 4) := by
    refine abs_le_of_sq_le_sq' ?_ (Real.exp_pos _).le |> fun h => abs_le.mpr h
    refine ht.trans_eq ?_
    have h₁ : r = Real.exp l := (Real.exp_log hr).symm
    have h₂ : √r = Real.exp (l / 2) := by rw [hl, Real.exp_half, Real.exp_log hr]
    rw [h₂]
    nth_rewrite 1 [h₁]
    rw [← Real.exp_add, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have hTr : Real.exp (3 * l / 4) ≤ r := by
    calc Real.exp (3 * l / 4) ≤ Real.exp l := Real.exp_le_exp.mpr (by linarith)
      _ = r := Real.exp_log hr
  have hbl : 16 * Real.exp 1 * d * ρ * b ≤ l := by
    refine le_trans ?_ h
    calc 16 * Real.exp 1 * d * ρ * b ≤ C₀ * b := mul_le_mul_of_nonneg_right (by linarith) hb
      _ ≤ _ := by nlinarith
  set x := 2 * d * b * |t| with hx
  have hx0 : 0 ≤ x := by positivity
  have hxX : x ≤ 2 * d * b * Real.exp (3 * l / 4) := by rw [hx]; gcongr
  -- the base of the power is at most `r^(-1/8)`
  have hbase : Real.exp 1 * x / ((m + 2 : ℕ) : ℝ) ≤ Real.exp (-(l / 8)) := by
    have hm0 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ hm0]
    have h₁ : r ≤ ρ * ((m + 2 : ℕ) : ℝ) := hm.trans (by push_cast; nlinarith)
    have h₂ : 2 * Real.exp 1 * d * ρ * b ≤ Real.exp (l / 8) := by
      have := Real.add_one_le_exp (l / 8)
      linarith
    have h₃ : Real.exp (l / 8) * Real.exp (3 * l / 4) = Real.exp (-(l / 8)) * r := by
      rw [← Real.exp_add]
      conv_rhs => rw [← Real.exp_log hr, ← hl, ← Real.exp_add]
      congr 1; ring
    refine le_of_mul_le_mul_right ?_ hρ0
    calc Real.exp 1 * x * ρ ≤ Real.exp 1 * (2 * d * b * Real.exp (3 * l / 4)) * ρ := by gcongr
      _ = 2 * Real.exp 1 * d * ρ * b * Real.exp (3 * l / 4) := by ring
      _ ≤ Real.exp (l / 8) * Real.exp (3 * l / 4) := by gcongr
      _ = Real.exp (-(l / 8)) * r := h₃
      _ ≤ Real.exp (-(l / 8)) * (ρ * ((m + 2 : ℕ) : ℝ)) := by gcongr
      _ = _ := by ring
  have hpow : x ^ (m + 2) / (m + 2).factorial ≤ Real.exp (-(2 * c) * (r * l)) := by
    refine (EvoAux.pow_div_factorial_le hx0 (m + 2)).trans
      ((pow_le_pow_left₀ (by positivity) hbase (m + 2)).trans ?_)
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have h₁ : 2 * c * r ≤ (m + 1) / 8 := by
      have h₂ : 2 * c * (ρ * (m + 1)) = (m + 1) / 8 := by
        rw [hc, lrRate, hρ]; field_simp; ring
      rw [← h₂]
      exact mul_le_mul_of_nonneg_left hm (by positivity)
    have h₂ := mul_le_mul_of_nonneg_right h₁ (by linarith : 0 ≤ l)
    push_cast
    linarith
  have hexp : Real.exp x ≤ Real.exp (c / 2 * (r * l)) := by
    refine Real.exp_le_exp.mpr (hxX.trans (le_trans ?_ t₂))
    calc 2 * d * b * Real.exp (3 * l / 4) ≤ 2 * d * b * r := by gcongr
      _ = _ := by ring
  have hdle : d ≤ Real.exp (c / 2 * (r * l)) := by
    have := Real.add_one_le_exp (c / 2 * (r * l)); linarith
  calc d * (x ^ (m + 2) / (m + 2).factorial * Real.exp x)
      ≤ Real.exp (c / 2 * (r * l)) * (Real.exp (-(2 * c) * (r * l)) * Real.exp (c / 2 * (r * l))) := by
        gcongr
    _ = _ := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-! ### Similar evolutions in a box and in a ball -/

section Boxes
variable {L r₀ : ℕ} [NeZero L] {G : Scales L r₀} {q : ℕ} {b : ℝ}

/-- The energy of an interaction with an eigenbasis. -/
def energyOf (H : Interaction L q r₀ b) : Gibbs.Energy (Word (Site L) q) :=
  Gibbs.Energy.ofHermitian H.energy (energy_isHermitian H)

theorem energyOf_mat (H : Interaction L q r₀ b) : (energyOf H).mat = H.energy :=
  Gibbs.Energy.ofHermitian_mat _ _

/-- The terms in the ball of radius `r_j` about `x`. -/
def ballInt (G : Scales L r₀) (H : Interaction L q r₀ b) (x : Site L) (j : ℕ) : Interaction L q r₀ b :=
  H.only fun Z => Z ⊆ thicken {x} (G.len j)

/-- The energy of a part of the terms. -/
theorem only_energy (H : Interaction L q r₀ b) (A : Finset (Site L) → Prop) [DecidablePred A] :
    (H.only A).energy = ∑ Z with A Z, H.term Z := by
  rw [Interaction.energy, sum_filter]
  refine sum_congr rfl fun Z _ => ?_
  split_ifs with h
  · exact Interaction.only_term_of_pos h
  · exact Interaction.only_term_of_neg h

theorem supportedOn_only_energy (H : Interaction L q r₀ b) (W : Finset (Site L)) :
    SupportedOn W (H.only fun Z => Z ⊆ W).energy := by
  rw [only_energy]
  exact SupportedOn.sum fun Z hZ => (H.support Z).mono (mem_filter.mp hZ).2

/-- **Locality of the evolution.** The evolutions of a local operator for the terms in a box and for the terms
in the ball of radius `r_j` are close up to the time `r_j^(3/4)`. -/
theorem near_ball (H : Interaction L q r₀ b) {x : Site L} {i j : ℕ}
    (hlog : lrThreshold r₀ * (1 + b) ≤ Real.log (G.len j)) (hj : j ≤ i) (hi : i ≤ G.p) {X : Finset (Site L)}
    (hx : x ∈ X) (hX : DiamLE X r₀) {A : Op (Site L) q} (hA : SupportedOn X A) :
    Near (energyOf (boxInt G H x i)) (energyOf (ballInt G H x j)) A
      (Real.exp (-lrRate r₀ * (G.len j * Real.log (G.len j)))) (G.len j * √(G.len j)) := by
  intro t
  have hb := strength_nonneg H
  have hr : (0 : ℝ) < G.len j := by exact_mod_cast G.len_pos j
  have hE := Real.exp_pos (-lrRate r₀ * (G.len j * Real.log (G.len j)))
  rw [energyOf_mat, energyOf_mat]
  rcases le_or_gt (t ^ 2) (G.len j * √(G.len j)) with ht | ht
  · -- short times: Lieb-Robinson
    have hlen := G.r₀_le_len j
    set m := G.len j / (r₀ + 1) - 2 with hm
    have hq : 1000 ≤ G.len j / (r₀ + 1) := by
      rw [Nat.le_div_iff_mul_le (Nat.succ_pos r₀)]; exact hlen
    have hm1 : m * (r₀ + 1) + 2 * (r₀ + 1) ≤ G.len j := by
      rw [← add_mul, hm, Nat.sub_add_cancel (by omega)]
      exact Nat.div_mul_le_self _ _
    have hm2 : (G.len j : ℝ) ≤ 3 * (r₀ + 1) * (m + 1) := by
      have h₁ := Nat.lt_div_mul_add (a := G.len j) (b := r₀ + 1) (Nat.succ_pos r₀)
      have h₂ : G.len j ≤ 3 * (r₀ + 1) * (m + 1) := by
        have h₃ : G.len j / (r₀ + 1) = m + 2 := by omega
        rw [h₃] at h₁
        have : 3 * (r₀ + 1) * (m + 1) = (m + 2) * (r₀ + 1) + (r₀ + 1) + 2 * m * (r₀ + 1) := by ring
        omega
      exact_mod_cast h₂
    have hball : thicken {x} (G.len j) ⊆ tileBox G x i := fun y hy => mem_box_of_dist (by
      rw [Scales.mem_ball] at hy
      have h₁ := G.len_le_side (hj.trans hi)
      have h₂ := G.side_mono hj
      omega)
    have h := H.evo_restrict (F := {Z | Z ⊆ thicken {x} (G.len j)}) (G := {Z | Z ⊆ tileBox G x i}) (m := m)
      (fun Z hZ => (mem_filter_univ Z).mpr (((mem_filter_univ Z).mp hZ).trans hball)) hA
      (fun Z hZ h₀ x' hx' z hz => by
        have h₁ : ¬ Z ⊆ thicken {x} (G.len j) := fun h₂ =>
          (mem_sdiff.mp hZ).2 ((mem_filter_univ Z).mpr h₂)
        obtain ⟨w, hw, hw'⟩ := not_subset.mp h₁
        rw [Scales.mem_ball] at hw'
        have h₂ := H.range Z h₀ w hw z hz
        have h₃ := hX x' hx' x hx
        have h₄ := Site.dist_triangle w z x
        have h₅ := Site.dist_triangle z x' x
        have h₆ := Site.dist_comm z x'
        have h₇ : m * (r₀ + 1) = m * r₀ + m := by ring
        omega) t
    rw [boxInt, ballInt, only_energy, only_energy]
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have hcard : (#X : ℝ) ≤ (2 * r₀ + 1) ^ 2 := by exact_mod_cast EvoAux.card_le_of_diamLE hX
    refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_
    refine (factorial_tail hb hr hlog hm2 ht).trans ?_
    have := Real.exp_pos ((t ^ 2 - G.len j * √(G.len j)) / 2)
    linarith
  · -- long times: the crude bound
    refine (norm_sub_le _ _).trans ?_
    rw [norm_evo (energy_isHermitian _), norm_evo (energy_isHermitian _), ← mul_two]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have := Real.one_le_exp (show 0 ≤ (t ^ 2 - G.len j * √(G.len j)) / 2 by linarith)
    linarith

end Boxes

/-! ### The numbers -/

section Numbers
variable {L r₀ : ℕ}

/-- The error `ε_j` of the comparison level `j` in a box. -/
def epsAt (G : Scales L r₀) (b : ℝ) (j : ℕ) : ℝ :=
  stepErr (boxStrength r₀ G.M * (b * G.len j))
    (Real.exp (-(tailRate r₀ / 8) * (G.len j * Real.log (G.len j))))

/-- The cost `κ_j` of the boundary of a box. -/
def costAt (G : Scales L r₀) (b : ℝ) (j : ℕ) : ℝ :=
  Real.exp (2 * (flowConst * (boxStrength r₀ G.M * (b * G.len j))))

/-- The error of the filters at the level `j`. -/
def filtAt (G : Scales L r₀) (j : ℕ) : ℝ :=
  filterErr (Real.exp (-lrRate r₀ * (G.len j * Real.log (G.len j)))) (G.len j * √(G.len j))

theorem filtAt_nonneg (G : Scales L r₀) (j : ℕ) : 0 ≤ filtAt G j := by unfold filtAt filterErr; positivity

theorem one_le_costAt (G : Scales L r₀) {b : ℝ} (hb : 0 ≤ b) (j : ℕ) : 1 ≤ costAt G b j := by
  have h₁ := flowConst_nonneg
  have h₂ : 0 ≤ boxStrength r₀ G.M := by unfold boxStrength; positivity
  exact Real.one_le_exp (by positivity)

theorem epsAt_nonneg (G : Scales L r₀) {b : ℝ} (hb : 0 ≤ b) (j : ℕ) : 0 ≤ epsAt G b j := by
  have h₁ := flowConst_nonneg
  have h₂ : 0 ≤ boxStrength r₀ G.M := by unfold boxStrength; positivity
  rw [epsAt, stepErr, sub_nonneg]
  exact Real.one_le_exp (by positivity)

/-- `exp x - 1 ≤ 2 x` for `x ≤ 1`. -/
theorem exp_sub_one_le {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1) : Real.exp x - 1 ≤ 2 * x := by
  have h := Real.abs_exp_sub_one_le (x := x) (by rwa [abs_of_nonneg h₀])
  rw [abs_of_nonneg h₀] at h
  exact (le_abs_self _).trans h

theorem stepErr_le {ρ Λ ω : ℝ} (hρ : 0 ≤ ρ) (hΛ : 0 ≤ Λ) (hω : 0 ≤ ω)
    (h : (4 * flowConst + 1) * Λ ≤ ρ / 2 * ω) :
    stepErr Λ (Real.exp (-ρ * ω)) ≤ 2 * Real.exp (-(ρ / 2) * ω) := by
  have hκ := flowConst_nonneg
  have hx : Real.exp (4 * (flowConst * Λ)) * (Λ * Real.exp (-ρ * ω)) ≤ Real.exp (-(ρ / 2) * ω) := by
    have h₁ : Λ ≤ Real.exp Λ := by have := Real.add_one_le_exp Λ; linarith
    calc _ ≤ Real.exp (4 * (flowConst * Λ)) * (Real.exp Λ * Real.exp (-ρ * ω)) := by gcongr
      _ = Real.exp ((4 * flowConst + 1) * Λ - ρ * ω) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  refine (exp_sub_one_le (by positivity) (hx.trans ?_)).trans (mul_le_mul_of_nonneg_left hx zero_le_two)
  exact Real.exp_le_one_iff.mpr (by nlinarith)

theorem filterErr_le {c l r : ℝ} (hr : 1 ≤ r) (h₁ : c ≤ l) (h₂ : c ≤ 1 / 4) :
    filterErr (Real.exp (-l * (r * Real.log r))) (r * √r) ≤ 6 * Real.exp (-c * (r * Real.log r)) := by
  have hr0 : 0 < r := by linarith
  have hω : 0 ≤ r * Real.log r := mul_nonneg hr0.le (Real.log_nonneg hr)
  have h₃ : Real.exp (-l * (r * Real.log r)) ≤ Real.exp (-c * (r * Real.log r)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h₄ : Real.exp (-(r * √r) / 2) ≤ Real.exp (-c * (r * Real.log r)) := Real.exp_le_exp.mpr (by
    have hy : 0 < √r := Real.sqrt_pos.mpr hr0
    have h₅ : Real.log r ≤ 2 * √r := by
      have h₆ : Real.log √r ≤ √r := (Real.log_le_sub_one_of_pos hy).trans (by linarith)
      rw [Real.log_sqrt hr0.le] at h₆
      linarith
    have h₆ : r * Real.log r ≤ r * (2 * √r) := mul_le_mul_of_nonneg_left h₅ hr0.le
    nlinarith)
  rw [filterErr]
  linarith

theorem exp_neg_le_half {x : ℝ} {n : ℕ} (h : (n : ℝ) ≤ x) : Real.exp (-x) ≤ (1 / 2) ^ n := by
  have h₁ : Real.exp (-1) ≤ 1 / 2 := by
    have h₂ : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le two_pos h₂
  calc Real.exp (-x) ≤ Real.exp ((n : ℝ) * (-1)) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (-1) ^ n := Real.exp_nat_mul _ _
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h₁ _

theorem final_le {κ₁ κ₂ f e K c ω : ℝ} (hκ : κ₁ ^ 2 * κ₂ ^ 2 = Real.exp K) (hK : K ≤ c / 4 * ω)
    (h10 : 10 ≤ c / 4 * ω) (h : 2 * f + 2 * e ≤ 14 * Real.exp (-c * ω)) :
    32 * κ₁ ^ 2 * (17 * κ₂ ^ 2 * (2 * f + 2 * e)) ≤ Real.exp (-(c / 2) * ω) := by
  have hnum : (7616 : ℝ) ≤ Real.exp 10 := by
    have h₁ : (2.7 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    calc (7616 : ℝ) ≤ 2.7 ^ 10 := by norm_num
      _ ≤ Real.exp 1 ^ 10 := pow_le_pow_left₀ (by norm_num) h₁ 10
      _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
  have hE := Real.exp_pos K
  have hE' := Real.exp_pos (-c * ω)
  calc 32 * κ₁ ^ 2 * (17 * κ₂ ^ 2 * (2 * f + 2 * e)) = 544 * (κ₁ ^ 2 * κ₂ ^ 2) * (2 * f + 2 * e) := by ring
    _ = 544 * Real.exp K * (2 * f + 2 * e) := by rw [hκ]
    _ ≤ 544 * Real.exp K * (14 * Real.exp (-c * ω)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = 7616 * (Real.exp K * Real.exp (-c * ω)) := by ring
    _ ≤ Real.exp (c / 4 * ω) * (Real.exp (c / 4 * ω) * Real.exp (-c * ω)) := by
        refine mul_le_mul (hnum.trans (Real.exp_le_exp.mpr h10)) ?_ (by positivity) (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hK) hE'.le
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-- The estimates for the numbers of one level, with `r = r_j`. -/
theorem numbers_core {C₀ K₁ K₂ ρ c₂ c₅ l b r κ₁ κ₂ : ℝ} {j : ℕ} (hC1 : 1 ≤ C₀) (hK0 : 0 ≤ K₁) (hρ0 : 0 < ρ)
    (hc₂ : c₂ ≤ l) (hc₂' : c₂ ≤ 1 / 4) (hc₅ : c₅ ≤ c₂) (hc₅' : c₅ ≤ ρ / 4) (hc₅0 : 0 < c₅)
    (q₁ : (4 * flowConst + 1) * K₁ * (2 / ρ) ≤ C₀) (q₂ : 16 / ρ ≤ C₀) (q₃ : 4 * K₂ / c₅ ≤ C₀)
    (q₄ : 40 / c₅ ≤ C₀)
    (hb : 0 ≤ b) (hr0 : 0 < r) (hlog : C₀ * (1 + b) ≤ Real.log r) (hj1 : ((j : ℝ) + 1) ≤ r)
    (hcost : κ₁ ^ 2 * κ₂ ^ 2 = Real.exp (K₂ * (b * r))) :
    stepErr (K₁ * (b * r)) (Real.exp (-ρ * (r * Real.log r))) ≤ (1 / 2) ^ (j + 4) ∧
      32 * κ₁ ^ 2 * (17 * κ₂ ^ 2 * (2 * filterErr (Real.exp (-l * (r * Real.log r))) (r * √r) +
        2 * stepErr (K₁ * (b * r)) (Real.exp (-ρ * (r * Real.log r))))) ≤
          Real.exp (-(c₅ / 2) * (r * Real.log r)) := by
  have hκ := flowConst_nonneg
  have hl : C₀ ≤ Real.log r := le_trans (by nlinarith) hlog
  have hr1 : 1 ≤ r := by
    have := Real.log_le_sub_one_of_pos hr0
    linarith
  have hω0 : 0 ≤ r * Real.log r := mul_nonneg hr0.le (by linarith)
  have a₁ := (le_mul_log hC1 hb hr0 hlog (ε := ρ / 2) (by positivity) (K := (4 * flowConst + 1) * K₁) (by
    calc (4 * flowConst + 1) * K₁ = ρ / 2 * ((4 * flowConst + 1) * K₁ * (2 / ρ)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left q₁ (by positivity))).2.2.1
  have a₂ := (le_mul_log hC1 hb hr0 hlog (ε := c₅ / 4) (by positivity) (K := K₂) (by
    calc K₂ = c₅ / 4 * (4 * K₂ / c₅) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left q₃ (by positivity))).2.2.1
  have a₃ := (le_mul_log hC1 hb hr0 hlog (ε := c₅ / 4) (by positivity) (K := 10) (by
    calc (10 : ℝ) = c₅ / 4 * (40 / c₅) := by field_simp; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left q₄ (by positivity))).1
  have hωj : 16 * ((j : ℝ) + 1) ≤ ρ * (r * Real.log r) := by
    calc 16 * ((j : ℝ) + 1) = ρ * ((j + 1) * (16 / ρ)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul hj1 (q₂.trans hl) (by positivity) hr0.le) hρ0.le
  have hf := filterErr_le hr1 hc₂ hc₂'
  have hΛ : 0 ≤ K₁ * (b * r) := by positivity
  rw [mul_assoc (4 * flowConst + 1)] at a₁
  generalize filterErr (Real.exp (-l * (r * Real.log r))) (r * √r) = f at *
  generalize r * Real.log r = ω at *
  generalize K₁ * (b * r) = Λ at *
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hε := stepErr_le hρ0.le hΛ hω0 a₁
  have hε' : stepErr Λ (Real.exp (-ρ * ω)) ≤ Real.exp (-(ρ / 4 * ω)) := by
    refine hε.trans ?_
    have h₁ : (2 : ℝ) ≤ Real.exp (ρ / 4 * ω) := by
      have := Real.add_one_le_exp (ρ / 4 * ω); linarith
    calc 2 * Real.exp (-(ρ / 2) * ω) ≤ Real.exp (ρ / 4 * ω) * Real.exp (-(ρ / 2) * ω) :=
          mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hhalf := exp_neg_le_half (x := ρ / 4 * ω) (n := j + 4) (by push_cast; linarith)
  refine ⟨hε'.trans hhalf, ?_⟩
  have e₁ : Real.exp (-c₂ * ω) ≤ Real.exp (-c₅ * ω) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hc₅) hω0)
  have e₂ : Real.exp (-(ρ / 4 * ω)) ≤ Real.exp (-c₅ * ω) := Real.exp_le_exp.mpr (by
    rw [neg_mul]; exact neg_le_neg (mul_le_mul_of_nonneg_right hc₅' hω0))
  exact final_le hcost a₂ a₃ (by linarith)

/-- **All errors are small.** If `log s` is at least a constant times `1 + b`, the factorial decay wins
against all powers of `e^(b r_j)`. -/
theorem numbers (r₀ M : ℕ) : ∃ C₀ c : ℝ, 1 ≤ C₀ ∧ 0 < c ∧ ∀ {L : ℕ} (G : Scales L r₀) {b : ℝ}, 0 ≤ b →
    G.M = M → C₀ * (1 + b) ≤ Real.log G.s → ∀ j, epsAt G b j ≤ (1 / 2) ^ (j + 4) ∧
      32 * costAt G b (j + 1) ^ 2 * (17 * costAt G b j ^ 2 * (2 * filtAt G j + 2 * epsAt G b j)) ≤
        Real.exp (-c * (G.len j * Real.log (G.len j))) := by
  have hρ0 : 0 < tailRate r₀ / 8 := div_pos (tailRate_pos r₀) (by norm_num)
  have hκ := flowConst_nonneg
  have hK0 : 0 ≤ boxStrength r₀ M := by rw [boxStrength]; positivity
  obtain ⟨c₂, hc₂, hc₂', hc₂0⟩ : ∃ c₂, c₂ ≤ lrRate r₀ ∧ c₂ ≤ 1 / 4 ∧ 0 < c₂ :=
    ⟨min (lrRate r₀) (1 / 4), min_le_left _ _, min_le_right _ _, lt_min (lrRate_pos r₀) (by norm_num)⟩
  obtain ⟨c₅, hc₅, hc₅', hc₅0⟩ : ∃ c₅, c₅ ≤ c₂ ∧ c₅ ≤ tailRate r₀ / 8 / 4 ∧ 0 < c₅ :=
    ⟨min c₂ (tailRate r₀ / 8 / 4), min_le_left _ _, min_le_right _ _, lt_min hc₂0 (by linarith)⟩
  have hK₂0 : 0 ≤ 4 * flowConst * boxStrength r₀ M * (M + 1) := by positivity
  have p₁ : 0 ≤ (4 * flowConst + 1) * boxStrength r₀ M * (2 / (tailRate r₀ / 8)) := by positivity
  have p₂ : 0 ≤ 16 / (tailRate r₀ / 8) := by positivity
  have p₃ : 0 ≤ 4 * (4 * flowConst * boxStrength r₀ M * (M + 1)) / c₅ := by positivity
  have p₄ : 0 ≤ 40 / c₅ := by positivity
  obtain ⟨C₀, hC1, q₁, q₂, q₃, q₄⟩ : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
      (4 * flowConst + 1) * boxStrength r₀ M * (2 / (tailRate r₀ / 8)) ≤ C₀ ∧ 16 / (tailRate r₀ / 8) ≤ C₀ ∧
      4 * (4 * flowConst * boxStrength r₀ M * (M + 1)) / c₅ ≤ C₀ ∧ 40 / c₅ ≤ C₀ :=
    ⟨1 + (4 * flowConst + 1) * boxStrength r₀ M * (2 / (tailRate r₀ / 8)) + 16 / (tailRate r₀ / 8) +
      4 * (4 * flowConst * boxStrength r₀ M * (M + 1)) / c₅ + 40 / c₅, by linarith, by linarith,
      by linarith, by linarith, by linarith⟩
  refine ⟨C₀, c₅ / 2, hC1, by linarith, fun {L} G {b} hb hM hs j => ?_⟩
  have hr0 : (0 : ℝ) < G.len j := by exact_mod_cast G.len_pos j
  have hsr : (G.s : ℝ) ≤ G.len j := by exact_mod_cast G.s_le_len j
  have hs0 : (0 : ℝ) < G.s := by exact_mod_cast G.s_pos
  have hj1 : ((j : ℝ) + 1) ≤ G.len j := by
    have h₂ : j + 1 ≤ G.len j := by
      have h₃ : j < G.M ^ j := Nat.lt_pow_self (lt_of_lt_of_le (by norm_num) G.hM)
      exact h₃.trans_le (Nat.le_mul_of_pos_right _ G.s_pos)
    exact_mod_cast h₂
  have hcost : costAt G b (j + 1) ^ 2 * costAt G b j ^ 2 =
      Real.exp (4 * flowConst * boxStrength r₀ M * (M + 1) * (b * G.len j)) := by
    rw [costAt, costAt, hM, G.len_succ, hM, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; push_cast; ring
  rw [filtAt, epsAt, hM]
  exact numbers_core hC1 hK0 hρ0 hc₂ hc₂' hc₅ hc₅' hc₅0 q₁ q₂ q₃ q₄ hb hr0
    (hs.trans (Real.log_le_log hs0 hsr)) hj1 hcost

/-- The errors of all levels multiply to at most `2`. -/
theorem prod_eps_le {ε : ℕ → ℝ} (h₀ : ∀ i, 0 ≤ ε i) (h : ∀ i, ε i ≤ (1 / 2) ^ (i + 4)) (m n : ℕ) :
    ∏ i ∈ Ico m n, (1 + ε i) ^ 4 ≤ 2 := by
  have h₁ : ∏ i ∈ Ico m n, (1 + ε i) ^ 4 ≤ ∏ i ∈ Ico m n, Real.exp (4 * ε i) := by
    refine prod_le_prod (fun i _ => by have := h₀ i; positivity) fun i _ => ?_
    rw [show 4 * ε i = ((4 : ℕ) : ℝ) * ε i by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by have := h₀ i; positivity) (by have := Real.add_one_le_exp (ε i); linarith) 4
  have h₂ : ∑ i ∈ Ico m n, 4 * ε i ≤ 1 / 2 := by
    have h₃ : ∑ i ∈ Ico m n, 4 * ε i ≤ ∑ i ∈ range n, (1 / 4) * (1 / 2 : ℝ) ^ i := by
      refine (sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.mpr (mem_Ico.mp hi).2)
        fun i _ _ => by have := h₀ i; positivity).trans (sum_le_sum fun i _ => ?_)
      calc 4 * ε i ≤ 4 * (1 / 2) ^ (i + 4) := mul_le_mul_of_nonneg_left (h i) (by norm_num)
        _ = _ := by rw [pow_add]; ring
    refine h₃.trans ?_
    rw [← mul_sum]
    have h₄ : ∑ i ∈ range n, (1 / 2 : ℝ) ^ i ≤ 2 := by
      rw [geom_sum_eq (by norm_num)]
      have : 0 < (1 / 2 : ℝ) ^ n := by positivity
      rw [div_le_iff_of_neg (by norm_num)]
      linarith
    linarith
  refine h₁.trans ?_
  rw [← Real.exp_sum]
  refine (Real.exp_le_exp.mpr h₂).trans ?_
  have h₃ : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  have h₄ := Real.exp_one_lt_d9
  nlinarith [Real.exp_pos (1 / 2)]

end Numbers

section Assembly
variable {L r₀ : ℕ} [NeZero L] {G : Scales L r₀} {q : ℕ} {b : ℝ} {H : Interaction L q r₀ b}

/-- The steps at the level `0` enlarge a set by `O(s)`. -/
theorem supportedOn_first_conj (H : Interaction L q r₀ b) {W : Finset (Site L)} {X : Op (Site L) q}
    (hX : SupportedOn W X) :
    SupportedOn (thicken W (576 * G.side 0)) ((G.Uamp H 0)ᴴ * X * G.Uamp H 0) := by
  have h := (G.cone_subset_of_zone (i := 0) (lo := 0 + 1) (Nat.zero_le _) (Nat.le_succ 0) le_rfl
    (List.Sublist.refl G.order) (fun Z hZ => (G.mem_order.mp hZ).1) (g := G.stepGate H rapid_A 0)
    (fun Z _ => G.region_subset_zone (Nat.zero_le _) (Nat.zero_le _)) W).1
  rw [← G.ampInv_A_eq, G.Uamp_eq]
  exact (supportedOn_conj _ hX).mono (h.trans (thicken_mono Subset.rfl (le_of_eq (by ring))))

theorem tileBox_subset_ball (x : Site L) (j : ℕ) :
    thicken (tileBox G x j) (576 * G.side 0) ⊆ thicken {x} (partRadius G j) := fun y hy => by
  obtain ⟨z, hz, h⟩ := mem_thicken.mp hy
  have h₁ := dist_le_of_mem_box hz
  have h₂ := G.side_mono (Nat.zero_le j)
  have h₃ := Site.dist_triangle y z x
  rw [Scales.mem_ball, partRadius]
  omega

/-- **The parts are local after the rotation.** -/
theorem supportedOn_frame_part {x : Site L} {𝒱 : Type*} {B : ℕ → 𝒱 → Op (Site L) q} {j : ℕ} (hj : j ≤ G.p)
    (hB : ∀ i ≤ G.p, ∀ v, SupportedOn (tileBox G x i) (B i v)) (v : 𝒱) :
    SupportedOn (thicken {x} (partRadius G j)) (frame G H * filterPart G H x B j v * (frame G H)ᴴ) := by
  have h := supportedOn_first_conj (G := G) H (supportedOn_rotated_part (H := H) hj hB v)
  have e : frame G H * filterPart G H x B j v * (frame G H)ᴴ =
      (G.Uamp H 0)ᴴ * (G.Uamp H G.p * filterPart G H x B j v * (G.Uamp H G.p)ᴴ) * G.Uamp H 0 := by
    rw [frame, conjTranspose_mul, conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
  rw [e]
  exact h.mono (tileBox_subset_ball x j)

theorem rootConj_eq_theta [NeZero q] (H : Interaction L q r₀ b) (X : Op (Site L) q) :
    rootConj H X = theta (energyOf H) X := by
  rw [theta_eq, energyOf_mat]; rfl

omit [NeZero L] in
/-- The bound at the length `r_j` in terms of the radius of the next part. -/
theorem decay_radius_le {c : ℝ} (hc : 0 < c) {j : ℕ} (hj : j + 1 ≤ G.p)
    (hlog : Real.log (2600 * (G.M : ℝ) ^ 2) ≤ Real.log (G.len j)) :
    Real.exp (-c * (G.len j * Real.log (G.len j))) ≤ Real.exp (-(c / (5200 * (G.M : ℝ) ^ 2)) *
      ((partRadius G (j + 1) : ℝ) * Real.log (partRadius G (j + 1) : ℝ))) := by
  have hM : (0 : ℝ) < G.M := by exact_mod_cast G.M_pos
  have hr : (0 : ℝ) < G.len j := by exact_mod_cast G.len_pos j
  have hK : (0 : ℝ) < 2600 * (G.M : ℝ) ^ 2 := by positivity
  have h₁ : ((partRadius G (j + 1) : ℝ)) ≤ 2600 * (G.M : ℝ) ^ 2 * G.len j := by
    have h₂ : partRadius G (j + 1) ≤ 2600 * (G.M ^ 2 * G.len j) :=
      Nat.mul_le_mul_left _ ((Nat.le_succ _).trans (G.side_succ_le hj))
    calc _ ≤ ((2600 * (G.M ^ 2 * G.len j) : ℕ) : ℝ) := by exact_mod_cast h₂
      _ = _ := by push_cast; ring
  have h₃ : (1 : ℝ) ≤ (partRadius G (j + 1) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by norm_num) (G.side_pos (j + 1))
  generalize (partRadius G (j + 1) : ℝ) = ρ at *
  generalize ((G.len j : ℕ) : ℝ) = r at *
  have h₄ : Real.log ρ ≤ 2 * Real.log r := by
    refine (Real.log_le_log (by linarith) h₁).trans ?_
    rw [Real.log_mul hK.ne' hr.ne']
    linarith
  have h₅ : ρ * Real.log ρ ≤ 2600 * (G.M : ℝ) ^ 2 * r * (2 * Real.log r) :=
    mul_le_mul h₁ h₄ (Real.log_nonneg h₃) (by positivity)
  refine Real.exp_le_exp.mpr ?_
  have h₆ : c / (5200 * (G.M : ℝ) ^ 2) * (2600 * (G.M : ℝ) ^ 2 * r * (2 * Real.log r)) =
      c * (r * Real.log r) := by field_simp; ring
  have h₇ := mul_le_mul_of_nonneg_left h₅ (show 0 ≤ c / (5200 * (G.M : ℝ) ^ 2) by positivity)
  linarith

/-- **All ratios are almost local, and all errors are small**, if `log s` is large. -/
theorem exists_allFactors (r₀ M : ℕ) : ∃ C₀ c c' : ℝ, 1 ≤ C₀ ∧ 0 < c ∧ 0 < c' ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b) (G : Scales L r₀), G.M = M →
      C₀ * (1 + b) ≤ Real.log G.s → (∀ x, AllFactors G H x (epsAt G b) (costAt G b)) ∧
        (∀ j, lrThreshold r₀ * (1 + b) ≤ Real.log (G.len j)) ∧
        (∀ j, 32 * costAt G b (j + 1) ^ 2 * (17 * costAt G b j ^ 2 * (2 * filtAt G j + 2 * epsAt G b j)) ≤
          Real.exp (-c * (G.len j * Real.log (G.len j)))) ∧
        ∀ j, j + 1 ≤ G.p → Real.exp (-c * (G.len j * Real.log (G.len j))) ≤
          Real.exp (-c' * ((partRadius G (j + 1) : ℝ) *
            Real.log (partRadius G (j + 1) : ℝ))) := by
  obtain ⟨C₁, c, hC₁, hc, h₁⟩ := numbers r₀ M
  obtain ⟨C₂, hC₂, h₂⟩ := gen_sub_le r₀
  obtain ⟨C₀, q₁, q₂, q₃, q₄⟩ : ∃ C₀ : ℝ, C₁ ≤ C₀ ∧ C₂ ≤ C₀ ∧ lrThreshold r₀ ≤ C₀ ∧
      Real.log (2600 * (M : ℝ) ^ 2) ≤ C₀ :=
    ⟨max (max C₁ C₂) (max (lrThreshold r₀) (Real.log (2600 * (M : ℝ) ^ 2))),
      (le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  have hC₀ : 1 ≤ C₀ := hC₁.trans q₁
  by_cases hM0 : M = 0
  · exact ⟨C₀, c, 1, hC₀, hc, one_pos, fun H G hM => absurd hM (by have := G.M_pos; omega)⟩
  have hM1 : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM0
  refine ⟨C₀, c, c / (5200 * (M : ℝ) ^ 2), hC₀, hc, by positivity, fun {L q} _ {b} H G hM hs => ?_⟩
  have hb := strength_nonneg H
  have hb1 : 0 ≤ 1 + b := by linarith
  have hlen : ∀ {C : ℝ}, C ≤ C₀ → ∀ j, C * (1 + b) ≤ Real.log (G.len j) := fun {C} hC j =>
    ((mul_le_mul_of_nonneg_right hC hb1).trans hs).trans
      (Real.log_le_log (by exact_mod_cast G.s_pos) (by exact_mod_cast G.s_le_len j))
  have hs₁ := (mul_le_mul_of_nonneg_right q₁ hb1).trans hs
  have hε : ∀ j, epsAt G b j ≤ (1 / 2) ^ (j + 4) := fun j => (h₁ G hb hM hs₁ j).1
  refine ⟨fun x => ⟨fun {ν} hν j hj => ?_, prod_eps_le (epsAt_nonneg G hb) hε, one_le_costAt G hb,
    epsAt_nonneg G hb⟩, hlen q₃, fun j => (h₁ G hb hM hs₁ j).2, fun j hj => ?_⟩
  · exact factor_cutRatio G hν hj (Real.exp_pos _).le
      (fun H' Z hZ w hw => h₂ H' G (hlen q₂ j) hν Z hZ w hw)
      ((hε j).trans (pow_le_one₀ (by norm_num) (by norm_num)))
  · have h₄ : Real.log (2600 * (G.M : ℝ) ^ 2) ≤ Real.log (G.len j) := by
      rw [hM]
      refine q₄.trans (le_trans ?_ (hlen le_rfl j))
      nlinarith
    have h₃ := decay_radius_le hc hj h₄
    rwa [hM] at h₃

variable {x : Site L} {X : Finset (Site L)} {A : Op (Site L) q}

/-- A local set lies in the ball of radius `r_j` about each of its points. -/
theorem subset_ball_of_diam (hx : x ∈ X) (hX : DiamLE X r₀) (j : ℕ) : X ⊆ thicken {x} (G.len j) :=
  fun y hy => by
  have h₁ := hX y hy x hx
  have h₂ := G.r₀_le_len j
  rw [Scales.mem_ball]
  omega

theorem ball_subset_tileBox {j : ℕ} (hj : j ≤ G.p) (x : Site L) :
    thicken {x} (G.len j) ⊆ tileBox G x j := fun y hy => by
  rw [Scales.mem_ball] at hy
  have := G.len_le_side hj
  exact mem_box_of_dist (by omega)

theorem ball_subset_inner {j : ℕ} (hj : j ≤ G.p) (x : Site L) : thicken {x} (G.len j) ⊆ innerBall G x j :=
  thicken_mono Subset.rfl (by have := G.len_le_side hj; omega)

theorem supp_box (H : Interaction L q r₀ b) (x : Site L) (j : ℕ) :
    SupportedOn (tileBox G x j) (energyOf (boxInt G H x j)).mat := by
  rw [energyOf_mat]; exact supportedOn_only_energy H _

theorem supp_ball (H : Interaction L q r₀ b) (x : Site L) (j : ℕ) :
    SupportedOn (thicken {x} (G.len j)) (energyOf (ballInt G H x j)).mat := by
  rw [energyOf_mat]; exact supportedOn_only_energy H _

end Assembly

/-! ### Filters in boxes -/

section Filters
variable {L r₀ : ℕ} [NeZero L] {G : Scales L r₀} {q : ℕ} [NeZero q] {b : ℝ} {H : Interaction L q r₀ b}
  {x : Site L} {X : Finset (Site L)} {A : Op (Site L) q} {j : ℕ}

/-- The filtered jump for the terms in the box of level `j`. -/
def boxJump (G : Scales L r₀) (H : Interaction L q r₀ b) (x : Site L) (A : Op (Site L) q) (j : ℕ) (v : ℝ) :
    Op (Site L) q := jumpAt (energyOf (boxInt G H x j)) A v

/-- The filtered energy term for the terms in the box of level `j`. -/
def boxEnergy (G : Scales L r₀) (H : Interaction L q r₀ b) (x : Site L) (A : Op (Site L) q) (j : ℕ)
    (_ : Unit) : Op (Site L) q := energyPart (energyOf (boxInt G H x j)) A

omit [NeZero q] in
theorem supp_boxJump (hx : x ∈ X) (hX : DiamLE X r₀) (hA : SupportedOn X A) (hj : j ≤ G.p) (v : ℝ) :
    SupportedOn (tileBox G x j) (boxJump G H x A j v) :=
  supportedOn_jumpAt (supp_box H x j)
    (hA.mono ((subset_ball_of_diam (G := G) hx hX j).trans (ball_subset_tileBox hj x))) v

omit [NeZero q] in
theorem supp_boxEnergy (hx : x ∈ X) (hX : DiamLE X r₀) (hA : SupportedOn X A) (hj : j ≤ G.p) (v : Unit) :
    SupportedOn (tileBox G x j) (boxEnergy G H x A j v) :=
  supportedOn_energyPart (supp_box H x j)
    (hA.mono ((subset_ball_of_diam (G := G) hx hX j).trans (ball_subset_tileBox hj x)))

variable (hlog : ∀ j, lrThreshold r₀ * (1 + b) ≤ Real.log (G.len j)) (hx : x ∈ X) (hX : DiamLE X r₀)
  (hA : SupportedOn X A)

omit [NeZero q] in
include hlog hx hX hA in
/-- The filtered jumps of neighboring boxes are close in the first norm. -/
theorem close_jump_left (hA1 : ‖A‖ ≤ 1) : Close (leftSize (Word (Site L) q)) G x (boxJump G H x A)
    (fun j v => jumpAt (energyOf (ballInt G H x j)) A v) (filtAt G) 1 where
  supp j hj v := (supportedOn_jumpAt (supp_ball H x j)
    (hA.mono (subset_ball_of_diam (G := G) hx hX j)) v).mono (ball_subset_inner ((Nat.le_succ j).trans hj) x)
  low j hj := jump_left_sub hA1 (Real.exp_pos _).le
    (near_ball H (hlog j) le_rfl ((Nat.le_succ j).trans hj) hx hX hA)
  high j hj := jump_left_sub hA1 (Real.exp_pos _).le (near_ball H (hlog j) (Nat.le_succ j) hj hx hX hA)
  size _ _ := jump_left _ hA1
  base := jump_left _ hA1
  nonneg j := filtAt_nonneg G j

include hlog hx hX hA in
/-- The filtered jumps of neighboring boxes are close in the second norm. -/
theorem close_jump_right (hAh : A.IsHermitian) (hA1 : ‖A‖ ≤ 1) : Close (rightSize (Word (Site L) q)) G x
    (fun j v => rootConj (boxInt G H x j) (boxJump G H x A j v))
    (fun j v => theta (energyOf (ballInt G H x j)) (jumpAt (energyOf (ballInt G H x j)) A v))
    (filtAt G) 1 := by
  simp only [rootConj_eq_theta]
  exact {
    supp := fun j hj v => (supportedOn_theta_jumpAt (supp_ball H x j)
      (hA.mono (subset_ball_of_diam (G := G) hx hX j)) hAh v).mono
        (ball_subset_inner ((Nat.le_succ j).trans hj) x)
    low := fun j hj => jump_right_sub hAh hA1 (Real.exp_pos _).le
      (near_ball H (hlog j) le_rfl ((Nat.le_succ j).trans hj) hx hX hA)
    high := fun j hj => jump_right_sub hAh hA1 (Real.exp_pos _).le
      (near_ball H (hlog j) (Nat.le_succ j) hj hx hX hA)
    size := fun j _ => jump_right _ hAh hA1
    base := jump_right _ hAh hA1
    nonneg := fun j => filtAt_nonneg G j }

/-- The errors for the energy terms, in units of `‖A‖`. -/
def energyErr (G : Scales L r₀) (A : Op (Site L) q) (j : ℕ) : ℝ := Real.exp (1 / 4) * ‖A‖ * filtAt G j

omit [NeZero q] in
theorem le_quarter_mul {y : ℝ} (hy : 0 ≤ y) : y ≤ Real.exp (1 / 4) * y :=
  le_mul_of_one_le_left hy (Real.one_le_exp (by norm_num))

omit [NeZero q] in
theorem le_energyErr (G : Scales L r₀) (A : Op (Site L) q) (j : ℕ) : ‖A‖ * filtAt G j ≤ energyErr G A j := by
  rw [energyErr, mul_assoc]; exact le_quarter_mul (mul_nonneg (norm_nonneg _) (filtAt_nonneg G j))

omit [NeZero q] in
include hlog hx hX hA in
/-- The filtered energy terms of neighboring boxes are close. -/
theorem close_energy_left : Close (opSize (Word (Site L) q)) G x (boxEnergy G H x A)
    (fun j _ => energyPart (energyOf (ballInt G H x j)) A) (energyErr G A) (Real.exp (1 / 4) * ‖A‖) where
  supp j hj _ := (supportedOn_energyPart (supp_ball H x j)
    (hA.mono (subset_ball_of_diam (G := G) hx hX j))).mono (ball_subset_inner ((Nat.le_succ j).trans hj) x)
  low j hj := (energy_sub_le (Real.exp_pos _).le
    (near_ball H (hlog j) le_rfl ((Nat.le_succ j).trans hj) hx hX hA)).trans (le_energyErr G A j)
  high j hj := (energy_sub_le (Real.exp_pos _).le
    (near_ball H (hlog j) (Nat.le_succ j) hj hx hX hA)).trans (le_energyErr G A j)
  size _ _ := (norm_energyPart_le _ A).trans (le_quarter_mul (norm_nonneg _))
  base := (norm_energyPart_le _ A).trans (le_quarter_mul (norm_nonneg _))
  nonneg j := (mul_nonneg (norm_nonneg _) (filtAt_nonneg G j)).trans (le_energyErr G A j)

include hlog hx hX hA in
/-- The filtered energy terms of neighboring boxes are close after the similarity `θ`. -/
theorem close_energy_right : Close (opSize (Word (Site L) q)) G x
    (fun j v => rootConj (boxInt G H x j) (boxEnergy G H x A j v))
    (fun j _ => theta (energyOf (ballInt G H x j)) (energyPart (energyOf (ballInt G H x j)) A))
    (energyErr G A) (Real.exp (1 / 4) * ‖A‖) := by
  simp only [rootConj_eq_theta]
  exact {
    supp := fun j hj v => (supportedOn_theta_energyPart (supp_ball H x j)
      (hA.mono (subset_ball_of_diam (G := G) hx hX j))).mono
        (ball_subset_inner ((Nat.le_succ j).trans hj) x)
    low := fun j hj => (theta_energy_sub_le (Real.exp_pos _).le
      (near_ball H (hlog j) le_rfl ((Nat.le_succ j).trans hj) hx hX hA)).trans_eq (mul_assoc _ _ _).symm
    high := fun j hj => (theta_energy_sub_le (Real.exp_pos _).le
      (near_ball H (hlog j) (Nat.le_succ j) hj hx hX hA)).trans_eq (mul_assoc _ _ _).symm
    size := fun j _ => norm_theta_energyPart_le _ A
    base := norm_theta_energyPart_le _ A
    nonneg := fun j => (mul_nonneg (norm_nonneg _) (filtAt_nonneg G j)).trans (le_energyErr G A j) }

omit [NeZero L] [NeZero q] in
/-- The two bounds of the parts in terms of the final number. -/
theorem jumpErr_le (hb : 0 ≤ b) {a E : ℝ} (ha : 0 ≤ a) (hE : 32 * costAt G b (j + 1) ^ 2 *
      (17 * costAt G b j ^ 2 * (2 * filtAt G j + 2 * epsAt G b j)) ≤ E) :
    32 * costAt G b (j + 1) ^ 2 * jumpErr (costAt G b) (epsAt G b) (fun j => a * filtAt G j) a j ≤
        a * (E / 2) ∧
      jumpErr (costAt G b) (epsAt G b) (fun j => a * filtAt G j) a j ≤ a * (E / 2) := by
  have h₁ := one_le_costAt G hb (j + 1)
  have h₂ := one_le_costAt G hb j
  have h₃ := filtAt_nonneg G j
  have h₄ := epsAt_nonneg G hb j
  have h₅ : 1 ≤ costAt G b (j + 1) ^ 2 := one_le_pow₀ h₁
  have e : 32 * costAt G b (j + 1) ^ 2 * jumpErr (costAt G b) (epsAt G b) (fun j => a * filtAt G j) a j =
      a * (32 * costAt G b (j + 1) ^ 2 *
        (17 * costAt G b j ^ 2 * (2 * filtAt G j + 2 * epsAt G b j)) / 2) := by rw [jumpErr]; ring
  have h₆ : 0 ≤ jumpErr (costAt G b) (epsAt G b) (fun j => a * filtAt G j) a j := by rw [jumpErr]; positivity
  have h₈ : 32 * costAt G b (j + 1) ^ 2 * jumpErr (costAt G b) (epsAt G b) (fun j => a * filtAt G j) a j ≤
      a * (E / 2) := by
    rw [e]; exact mul_le_mul_of_nonneg_left (by linarith) ha
  refine ⟨h₈, le_trans ?_ h₈⟩
  nlinarith

omit [NeZero q] in
/-- The parts of a Hermitian filter are Hermitian. -/
theorem part_isHermitian {𝒱 : Type*} {B : ℕ → 𝒱 → Op (Site L) q} {v : 𝒱}
    (hB : ∀ j, (B j v).IsHermitian) (j : ℕ) : (filterPart G H x B j v).IsHermitian := by
  have h₁ : ∀ j, (lifted G H x B j v).IsHermitian := fun j => isHermitian_mul_mul_conjTranspose _ (hB j)
  cases j with
  | zero => exact isHermitian_conjTranspose_mul_mul _ (h₁ 0)
  | succ j => exact isHermitian_conjTranspose_mul_mul _ ((h₁ (j + 1)).sub (h₁ j))

theorem quarter_le : Real.exp (1 / 4) ≤ 2 := by
  have h₁ : Real.exp (1 / 4) ^ 4 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  have h₂ := Real.exp_one_lt_d9
  by_contra h
  push Not at h
  have h₃ : (2 : ℝ) ^ 4 ≤ Real.exp (1 / 4) ^ 4 := pow_le_pow_left₀ (by norm_num) h.le 4
  rw [h₁] at h₃
  norm_num at h₃
  linarith

omit [NeZero L] in
theorem decay_le_one (G : Scales L r₀) {c : ℝ} (hc : 0 < c) (j : ℕ) :
    Real.exp (-c * (G.len j * Real.log (G.len j))) ≤ 1 := by
  have h₃ : 0 ≤ (G.len j : ℝ) * Real.log (G.len j) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast G.len_pos j))
  exact Real.exp_le_one_iff.mpr (by nlinarith)

end Filters

/-! ### The Pauli matrices -/

section Pauli
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem supportedOn_pauliAt (p : V × Fin 3) : SupportedOn {p.1} (pauliAt p) := by
  have h : ∀ x, x ∉ ({p.1} : Finset V) → (if x = p.1 then pauli p.2 else 1) = 1 := fun x hx =>
    if_neg (by simpa using hx)
  constructor
  · intro i j hij
    simp only [AgreeOff, not_forall] at hij
    obtain ⟨x, hx, hne⟩ := hij
    rw [pauliAt, productOp_apply]
    exact prod_eq_zero (mem_univ x) (by rw [h x hx, one_apply_ne hne])
  · intro i j i' j' hij hij' hi hj
    rw [pauliAt, productOp_apply, productOp_apply]
    refine prod_congr rfl fun x _ => ?_
    by_cases hx : x ∈ ({p.1} : Finset V)
    · rw [hi x hx, hj x hx]
    · rw [h x hx, hij x hx, hij' x hx, one_apply_eq, one_apply_eq]

theorem norm_pauliAt_le (p : V × Fin 3) : ‖(pauliAt p : Op V 2)‖ ≤ 1 := by
  have h : (pauliAt p : Op V 2) ∈ unitary (Op V 2) := by
    rw [Unitary.mem_iff, star_eq_conjTranspose, (BiasBound.pauliAt_isHermitian p).eq]
    exact ⟨BiasBound.pauliAt_mul_self p, BiasBound.pauliAt_mul_self p⟩
  exact (CStarRing.norm_of_mem_unitary h).le

end Pauli

end LocalFilter

open LocalFilter

/-! ### Lemma 8 -/

section Statements
variable {L r₀ : ℕ} [NeZero L] {q : ℕ} [NeZero q] {b : ℝ}

/-- **The conclusion of Lemma 8 for a filtered jump.** The filtered jump `A_v` is the sum of the operators
`D j v` for `j = 0, …, G.p`. Write `ℓ_j = partRadius G j`.
* After the rotation by the unitary `frame G H` the operator `D j v` acts in the ball of radius `ℓ_j` about
  `x`.
* Both norms (48) are at most `8` for `D 0`, and at most `e^(-c ℓ_j log ℓ_j)` for `D j` with `j ≥ 1`. -/
structure LocalizedJump (H : Interaction L q r₀ b) (G : Scales L r₀) (x : Site L) (A : Op (Site L) q) (c : ℝ)
    (D : ℕ → ℝ → Op (Site L) q) : Prop where
  sum_eq : ∀ v, jumpAt (Gibbs.Energy.ofHermitian H.energy (energy_isHermitian H)) A v =
    ∑ j ∈ range (G.p + 1), D j v
  continuous : ∀ j ≤ G.p, Continuous (D j)
  supp : ∀ j ≤ G.p, ∀ v,
    SupportedOn (thicken {x} (partRadius G j)) (frame G H * D j v * (frame G H)ᴴ)
  first : FilterBound (Gibbs.Energy.ofHermitian H.energy (energy_isHermitian H)) (D 0) 8
  later : ∀ j, 1 ≤ j → j ≤ G.p →
    FilterBound (Gibbs.Energy.ofHermitian H.energy (energy_isHermitian H)) (D j)
      (Real.exp (-c * (partRadius G j * Real.log (partRadius G j))))

/-- **The conclusion of Lemma 8 for a filtered energy term.** The filtered term `D_h` of Eq. (47) is the sum
of the Hermitian operators `D j` for `j = 0, …, G.p`. They are local after the rotation as in
`LocalizedJump`. Both `‖D j‖` and `‖θ(D j)‖` are at most `8 ‖h‖` for `j = 0`, and at most
`e^(-c ℓ_j log ℓ_j) ‖h‖` for `j ≥ 1`. -/
structure LocalizedTerm (H : Interaction L q r₀ b) (G : Scales L r₀) (x : Site L) (h : Op (Site L) q) (c : ℝ)
    (D : ℕ → Op (Site L) q) : Prop where
  sum_eq : energyPart (Gibbs.Energy.ofHermitian H.energy (energy_isHermitian H)) h =
    ∑ j ∈ range (G.p + 1), D j
  hermitian : ∀ j, (D j).IsHermitian
  supp : ∀ j ≤ G.p, SupportedOn (thicken {x} (partRadius G j)) (frame G H * D j * (frame G H)ᴴ)
  first : ‖D 0‖ ≤ 8 * ‖h‖ ∧
    ‖theta (Gibbs.Energy.ofHermitian H.energy (energy_isHermitian H)) (D 0)‖ ≤ 8 * ‖h‖
  later : ∀ j, 1 ≤ j → j ≤ G.p →
    ‖D j‖ ≤ Real.exp (-c * (partRadius G j * Real.log (partRadius G j))) * ‖h‖ ∧
      ‖theta (Gibbs.Energy.ofHermitian H.energy (energy_isHermitian H)) (D j)‖ ≤
        Real.exp (-c * (partRadius G j * Real.log (partRadius G j))) * ‖h‖

end Statements

/-- **Lemma 8 for the jumps.** Let the Hermitian matrix `A` with `‖A‖ ≤ 1` act on a set of diameter at most
`r₀` that contains `x`, for instance a Pauli matrix at the site `x`. If `log s ≥ C₀ (1 + b)` for the size `s`
of the cells, the filtered jump `A_v` has a decomposition as in `LocalizedJump`. The constants depend only on
the range `r₀` and on the ratio `M` of the lengths. -/
theorem exists_localizedJump (r₀ M : ℕ) : ∃ C₀ c : ℝ, 1 ≤ C₀ ∧ 0 < c ∧
    ∀ {L q : ℕ} [NeZero L] [NeZero q] {b : ℝ} (H : Interaction L q r₀ b) (G : Scales L r₀), G.M = M →
      C₀ * (1 + b) ≤ Real.log G.s → ∀ (x : Site L) (X : Finset (Site L)) (A : Op (Site L) q), x ∈ X →
        DiamLE X r₀ → SupportedOn X A → A.IsHermitian → ‖A‖ ≤ 1 → ∃ D, LocalizedJump H G x A c D := by
  obtain ⟨C₀, c, c', hC₀, hc, hc', h⟩ := exists_allFactors r₀ M
  refine ⟨C₀, c', hC₀, hc', fun {L q} _ _ {b} H G hM hs x X A hx hX hA hAh hA1 => ?_⟩
  obtain ⟨hF, hlog, hE, hrad⟩ := h H G hM hs
  have hb := strength_nonneg H
  have hB : ∀ i ≤ G.p, ∀ v, SupportedOn (tileBox G x i) (boxJump G H x A i v) := fun i hi v =>
    supp_boxJump hx hX hA hi v
  obtain ⟨n₁, n₂⟩ := part_first (hF x) (close_jump_left (H := H) hlog hx hX hA hA1) hB
  obtain ⟨m₁, m₂⟩ := part_second (hF x) (close_jump_right (H := H) hlog hx hX hA hAh hA1) hB
  simp only [rootConj_eq_theta] at m₁ m₂
  have key : ∀ j, 32 * costAt G b (j + 1) ^ 2 * jumpErr (costAt G b) (epsAt G b) (filtAt G) 1 j ≤
      Real.exp (-c * (G.len j * Real.log (G.len j))) ∧ jumpErr (costAt G b) (epsAt G b) (filtAt G) 1 j ≤
        Real.exp (-c * (G.len j * Real.log (G.len j))) := fun j => by
    have h₁ := jumpErr_le hb zero_le_one (hE j)
    have h₂ := Real.exp_pos (-c * (G.len j * Real.log (G.len j)))
    simp only [one_mul] at h₁
    exact ⟨h₁.1.trans (by linarith), h₁.2.trans (by linarith)⟩
  refine ⟨filterPart G H x (boxJump G H x A), fun v => ?_, fun j hj => ?_,
    fun j hj v => supportedOn_frame_part hj hB v, ?_, fun j hj hjp => ?_⟩
  · rw [sum_part, boxJump, boxInt_top]; rfl
  · cases j with
    | zero => exact n₁.2.1
    | succ j => exact (n₂ j hj).2.1
  · refine filterBound_of_sizes ((leftSize _).mono n₁ (by norm_num)) ((rightSize _).mono m₁ ?_)
    have h₁ := (key 0).2
    have h₂ := decay_le_one G hc 0
    linarith
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hj)
    exact filterBound_of_sizes ((leftSize _).mono (n₂ i hjp) ((key i).2.trans (hrad i hjp)))
      ((rightSize _).mono (m₂ i hjp) ((key i).1.trans (hrad i hjp)))

/-- **Lemma 8 for the jumps of the CKG dynamics**, the Pauli matrices at the sites. -/
theorem exists_localizedJump_pauliAt (r₀ M : ℕ) : ∃ C₀ c : ℝ, 1 ≤ C₀ ∧ 0 < c ∧
    ∀ {L : ℕ} [NeZero L] {b : ℝ} (H : Interaction L 2 r₀ b) (G : Scales L r₀), G.M = M →
      C₀ * (1 + b) ≤ Real.log G.s → ∀ p : Site L × Fin 3, ∃ D, LocalizedJump H G p.1 (pauliAt p) c D := by
  obtain ⟨C₀, c, hC₀, hc, h⟩ := exists_localizedJump r₀ M
  exact ⟨C₀, c, hC₀, hc, fun {L} _ {b} H G hM hs p => h H G hM hs p.1 {p.1} (pauliAt p) (mem_singleton_self _)
    (GateCalculus.diamLE_singleton _ _) (supportedOn_pauliAt p) (BiasBound.pauliAt_isHermitian p)
    (norm_pauliAt_le p)⟩

/-- **Lemma 8 for the energy.** Let the Hermitian matrix `h` act on a set of diameter at most `r₀` that
contains `x`, for instance `h = H.term X` for a nonempty set `X`. If `log s ≥ C₀ (1 + b)`, the filtered term
`D_h` of Eq. (47) has a decomposition as in `LocalizedTerm`. The filtered terms sum to `K`, see
`sum_energyPart_term`. -/
theorem exists_localizedTerm (r₀ M : ℕ) : ∃ C₀ c : ℝ, 1 ≤ C₀ ∧ 0 < c ∧
    ∀ {L q : ℕ} [NeZero L] [NeZero q] {b : ℝ} (H : Interaction L q r₀ b) (G : Scales L r₀), G.M = M →
      C₀ * (1 + b) ≤ Real.log G.s → ∀ (x : Site L) (X : Finset (Site L)) (h : Op (Site L) q), x ∈ X →
        DiamLE X r₀ → SupportedOn X h → h.IsHermitian → ∃ D, LocalizedTerm H G x h c D := by
  obtain ⟨C₀, c, c', hC₀, hc, hc', hall⟩ := exists_allFactors r₀ M
  refine ⟨C₀, c', hC₀, hc', fun {L q} _ _ {b} H G hM hs x X h hx hX hA hAh => ?_⟩
  obtain ⟨hF, hlog, hE, hrad⟩ := hall H G hM hs
  have hb := strength_nonneg H
  have hB : ∀ i ≤ G.p, ∀ v, SupportedOn (tileBox G x i) (boxEnergy G H x h i v) := fun i hi v =>
    supp_boxEnergy hx hX hA hi v
  obtain ⟨n₁, n₂⟩ := part_first (hF x) (close_energy_left (H := H) hlog hx hX hA) hB
  obtain ⟨m₁, m₂⟩ := part_second (hF x) (close_energy_right (H := H) hlog hx hX hA) hB
  simp only [rootConj_eq_theta] at m₁ m₂
  have ht := norm_nonneg h
  have ha : 0 ≤ Real.exp (1 / 4) * ‖h‖ := mul_nonneg (Real.exp_pos _).le ht
  have ha2 : Real.exp (1 / 4) * ‖h‖ ≤ 2 * ‖h‖ := mul_le_mul_of_nonneg_right quarter_le ht
  have key : ∀ j, 32 * costAt G b (j + 1) ^ 2 * jumpErr (costAt G b) (epsAt G b) (energyErr G h)
        (Real.exp (1 / 4) * ‖h‖) j ≤ Real.exp (-c * (G.len j * Real.log (G.len j))) * ‖h‖ ∧
      jumpErr (costAt G b) (epsAt G b) (energyErr G h) (Real.exp (1 / 4) * ‖h‖) j ≤
        Real.exp (-c * (G.len j * Real.log (G.len j))) * ‖h‖ := fun j => by
    have h₁ := jumpErr_le hb ha (hE j)
    have h₂ := Real.exp_pos (-c * (G.len j * Real.log (G.len j)))
    have h₃ : Real.exp (1 / 4) * ‖h‖ * (Real.exp (-c * (G.len j * Real.log (G.len j))) / 2) ≤
        Real.exp (-c * (G.len j * Real.log (G.len j))) * ‖h‖ :=
      (mul_le_mul_of_nonneg_right ha2 (by positivity)).trans_eq (by ring)
    exact ⟨h₁.1.trans h₃, h₁.2.trans h₃⟩
  refine ⟨fun j => filterPart G H x (boxEnergy G H x h) j (), ?_, fun j => ?_, fun j hj =>
    supportedOn_frame_part hj hB (), ⟨?_, ?_⟩, fun j hj hjp => ?_⟩
  · rw [sum_part, boxEnergy, boxInt_top]; rfl
  · exact part_isHermitian (B := boxEnergy G H x h) (v := ()) (fun j => energyPart_isHermitian _ hAh) j
  · exact (show _ ≤ _ from n₁).trans (by linarith)
  · refine (show _ ≤ _ from m₁).trans ?_
    have h₁ := (key 0).2.trans (mul_le_mul_of_nonneg_right (decay_le_one G hc 0) ht)
    linarith
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hj)
    have h₁ := mul_le_mul_of_nonneg_right (hrad i hjp) ht
    exact ⟨(show _ ≤ _ from n₂ i hjp).trans ((key i).2.trans h₁),
      (show _ ≤ _ from m₂ i hjp).trans ((key i).1.trans h₁)⟩

/-- The filtered terms of an interaction sum to its energy, `∑ Z, D_Z = K` in Eq. (47). -/
theorem sum_energyPart_term {L q r₀ : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b) :
    ∑ Z, energyPart (Gibbs.Energy.ofHermitian H.energy (energy_isHermitian H)) (H.term Z) = H.energy := by
  have h := sum_energyPart (Gibbs.Energy.ofHermitian H.energy (energy_isHermitian H)) univ H.term
    (Gibbs.Energy.ofHermitian_mat _ _).symm
  rwa [Gibbs.Energy.ofHermitian_mat] at h

/-- The term of the empty set is a multiple of the identity. The filter and the conjugation `θ` do not change
it. -/
theorem energyPart_term_empty {L q r₀ : ℕ} [NeZero L] [NeZero q] {b : ℝ} (H : Interaction L q r₀ b)
    (D : Gibbs.Energy (Word (Site L) q)) :
    energyPart D (H.term ∅) = H.term ∅ ∧ theta D (H.term ∅) = H.term ∅ := by
  rw [(H.support ∅).eq_smul_one]
  exact energyPart_smul_one D _

/-! ### Two facts for the sums over the parts -/

/-- A ball of radius `r` lies in a box with sides `2 r + 1`. -/
theorem ball_subset_box {L : ℕ} [NeZero L] (x : Site L) (r : ℕ) :
    thicken {x} r ⊆ box (x.1 - r) (x.2 - r) (2 * r + 1) (2 * r + 1) := fun y hy => by
  rw [Scales.mem_ball, Site.dist] at hy
  -- the coordinates of `y` relative to the corner of the box
  have key : ∀ u v : ZMod L, cyc (u - v) ≤ r → ∃ i < 2 * r + 1, v - (r : ZMod L) + (i : ZMod L) = u := by
    intro u v h
    set w : ℤ := (u - v).valMinAbs with hw
    have h₁ : w.natAbs ≤ r := h
    refine ⟨(w + r).toNat, by omega, ?_⟩
    have h₂ : (((w + r).toNat : ℕ) : ZMod L) = ((w + r : ℤ) : ZMod L) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    rw [h₂, Int.cast_add, Int.cast_natCast, hw, ZMod.coe_valMinAbs]
    ring
  obtain ⟨i, hi, h₁⟩ := key y.1 x.1 (by omega)
  obtain ⟨j, hj, h₂⟩ := key y.2 x.2 (by omega)
  exact mem_box.mpr ⟨i, hi, j, hj, Prod.ext h₁ h₂⟩

/-- **The bounds (49) pay for every factor `e^(C ℓ)`**, uniformly in the volume: the sum of
`e^(C ℓ_j) e^(-c ℓ_j log ℓ_j)` over all levels is bounded, because the radii `ℓ_j` are different integers. -/
theorem exists_sum_radius_le (C : ℝ) {c : ℝ} (hc : 0 < c) : ∃ K : ℝ, ∀ {L r₀ : ℕ} (G : Scales L r₀),
    ∑ j ∈ range (G.p + 1), Real.exp (C * partRadius G j) *
      Real.exp (-c * (partRadius G j * Real.log (partRadius G j))) ≤ K := by
  set f : ℕ → ℝ := fun n => Real.exp (C * n) * Real.exp (-c * (n * Real.log n))
  have hs : Summable f := by
    refine Summable.of_norm_bounded_eventually_nat Real.summable_exp_neg_nat ?_
    filter_upwards [Filter.eventually_ge_atTop ⌈Real.exp ((C + 1) / c)⌉₊] with n hn
    have h₁ : Real.exp ((C + 1) / c) ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    have h₂ : (C + 1) / c ≤ Real.log n := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h₁)).mpr h₁
    rw [div_le_iff₀ hc] at h₂
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    change Real.exp (C * n) * Real.exp (-c * (n * Real.log n)) ≤ _
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h₃ := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) n)
    linarith
  refine ⟨∑' n, f n, fun {L r₀} G => ?_⟩
  have hinj : Set.InjOn (partRadius G) (range (G.p + 1)) := by
    have hlt : ∀ i j, i < j → j ≤ G.p → partRadius G i < partRadius G j := fun i j hij hj => by
      have h₁ := side_step (G := G) (j := i) (by omega)
      have h₂ : G.side (i + 1) ≤ G.side j := G.side_mono (Nat.succ_le_of_lt hij)
      have h₃ := G.side_pos i
      rw [partRadius, partRadius]
      omega
    intro i hi j hj hij
    have hi := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hj := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hij (hlt i j h hj).ne
    · exact h
    · exact absurd hij (hlt j i h hi).ne'
  calc _ = ∑ n ∈ (range (G.p + 1)).image (partRadius G), f n := (sum_image hinj).symm
    _ ≤ _ := hs.sum_le_tsum _ fun n _ => by positivity

end LocalExpectations
