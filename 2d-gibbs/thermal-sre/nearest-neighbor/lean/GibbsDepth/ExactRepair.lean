import GibbsDepth.ExactRoomAux
import GibbsDepth.ThermalBlocks

/-!
# Lemma 35 with exact data (part D of the change of scale with circuits)

`exact_repair` proves `ExactRepairStatement q r₀` (ScaleCircuits.lean): the repair on the data, Lemma 35, at any scale
`ρ ≥ X` for the common amplitude `V` through the length `X`, with exact data for the gates of the repair.

**The proof.** The existential part is `DataRepair.exists_weights` for an approximant `V'` of `V` that is constructed
here: every thermal gate is rounded once, `g ↦ 1 + B` with an exact block of `B ≈ g - 1` (`ExactRoom.rnd`, from
`exists_thermal_blocks` and `exists_blockGate_lengthLayers` at the error `e^{-ρ^16}`), and the initial gates are kept.
A repair gate is `H = V' K V'⁻¹` on the cone of a tile. Its exact data come from `ExactRoom.exists_push_pair`: the
gates of `V'` have exact blocks, and approximate inverses with exact blocks (the truncated Neumann series of order
`J = ρ ^ 12` for the rounded gates, exact synthesis for the initial gates). So `H - 1 = Y (1 + R)⁻¹` with exact blocks of
`Y` and `R` at the scale `e^{-ρ²}`.

The layers of the repair are those of `exists_repairLayers`, with a separation `r` inside each layer
(`exists_repairLayers_sep`), so that the conjugation by a frame of range `r` keeps every layer disjoint (used in
`ExactRoom.lean`). `exact_repair_sep` is the version with the separation.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
open Blocks WordPhase GateBlocks DataRepair ThermalBlocks Restoration LengthSteps

namespace ExactRoom

/-! ### The layers of the repair, separated -/

section Layers
variable {L q : ℕ} [NeZero L] [NeZero q] {ρ N : ℕ} {K t : ℝ} {V : List (Gate (Site L) q)}

/-- **The layers of the repair, separated.** As `exists_repairLayers`, but within each layer the `r`-neighborhoods of
the supports are disjoint. For `r = 0` there are `442` layers, for `r ≤ ρ` at most `730`. -/
theorem exists_repairLayers_sep (hρ : 1 ≤ ρ) (r : ℕ) (hV : CommonAmplitude ρ N K V) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1 / 6) (y : Site L → NoiseIndex q) : ∃ H : List (List (Gate (Site L) q)),
      Layered (9 * (7 + 2 * r / ρ) ^ 2 + 1) (6 * ρ) H ∧
      (∀ m ∈ H, m.Pairwise fun g h => Disjoint (nbhd g.supp r) (nbhd h.supp r)) ∧
      gprod H.flatten = gprod V * noiseAll t y * ginv V ∧ ∀ g ∈ H.flatten, IsRepairGate ρ t V g := by
  classical
  obtain ⟨n₀, hs, hsize, hprod⟩ := MakingRoom.exists_noiseGates ht0 ht1 y
  have hL : 1 ≤ L := NeZero.one_le
  obtain ⟨w, hw⟩ : ∃ w, w = min ρ L := ⟨_, rfl⟩
  have hw1 : 1 ≤ w := by omega
  obtain ⟨n, hn, -, hwn, hnw⟩ := exists_arc_number hw1 (show w ≤ L by omega)
  have hdiam : ∀ k, DiamLE (tile L n k) (4 * w) := fun k => (tile_diamLE hn k).mono (by omega)
  -- the group of a tile
  have hZ : ∀ x ∈ (univ : Finset (Site L)).toList, (n₀ x).supp ⊆ tile L n (tileIdx n x) := fun x _ => by
    rw [hs, singleton_subset_iff]; exact mem_tile_self n x
  set T : ℕ × ℕ → Gate (Site L) q := fun k => Gate.group (tile L n k)
    (((univ : Finset (Site L)).toList.filter fun x => tileIdx n x = k).map n₀)
    (GateCalculus.supp_subset_of_mem_block hZ k) with hT
  have e₁ : noiseAll t y = gprod ((tileIndices n).toList.map T) := by
    rw [hprod]
    refine gprod_eq_blocks (tileIdx n) (tileIndices n).toList (nodup_toList _) (tile L n) n₀ _
      (fun x _ => mem_toList.mpr (tileIdx_mem hn x)) hZ ?_
    refine (nodup_toList _).imp fun hne _ => Gate.commute ?_
    rw [hs, hs]; exact disjoint_singleton.mpr hne
  have hcone : ∀ k, cone V.reverse (tile L n k) ⊆ nbhd (tile L n k) ρ := fun k => hV.cone_reverse_subset _
  -- the radius for the count of the tiles that meet
  set Rm : ℕ := if ρ ≤ L then 2 * ρ + 2 * r else L with hRm
  have hcount : 9 * (1 + (Rm + 4 * w) / w) ^ 2 ≤ 9 * (7 + 2 * r / ρ) ^ 2 := by
    by_cases hρL : ρ ≤ L
    · have hwρ : w = ρ := by omega
      rw [hRm, if_pos hρL, hwρ]
      have e : (2 * ρ + 2 * r + 4 * ρ) / ρ = 2 * r / ρ + 6 := by
        rw [show 2 * ρ + 2 * r + 4 * ρ = 2 * r + 6 * ρ by ring, Nat.add_mul_div_right _ _ (by omega)]
      rw [e]
      exact Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left (by generalize 2 * r / ρ = u; omega) 2)
    · have hwL : w = L := by omega
      rw [hRm, if_neg hρL, hwL, show L + 4 * L = 5 * L by ring, Nat.mul_div_cancel _ (by omega)]
      exact Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left (by generalize 2 * r / ρ = u; omega) 2)
  -- the layers
  obtain ⟨ls, h₁, h₂, h₃, h₄⟩ := exists_index_layers_of_commute (l := (tileIndices n).toList)
    (D := 9 * (7 + 2 * r / ρ) ^ 2) (fun k => nbhd (cone V.reverse (tile L n k)) r) (nodup_toList _)
    fun k _ => by
      refine (card_le_card fun k' hk' => ?_).trans ((card_tiles_meeting_le hn hw1 hwn (hdiam k) Rm).trans
        hcount)
      rw [mem_filter, List.mem_toFinset, mem_toList] at hk'
      obtain ⟨z, hz, hz'⟩ := not_disjoint_iff.mp hk'.2.2
      obtain ⟨z₁, hz₁, d₁⟩ := mem_nbhd.mp hz
      obtain ⟨x, hx, d₂⟩ := mem_nbhd.mp (hcone k hz₁)
      obtain ⟨z₂, hz₂, d₃⟩ := mem_nbhd.mp hz'
      obtain ⟨x₁, hx₁, d₄⟩ := mem_nbhd.mp (hcone k' hz₂)
      refine mem_filter.mpr ⟨hk'.1, x₁, hx₁, x, hx, ?_⟩
      rw [hRm]
      split_ifs with hρL
      · have g₁ := Site.dist_triangle x₁ z₂ x
        have g₂ := Site.dist_triangle z₂ z x
        have g₃ := Site.dist_triangle z z₁ x
        have c₁ := Site.dist_comm z z₁
        have c₂ := Site.dist_comm z₁ x
        omega
      · exact Site.dist_le x₁ x
  have hc : (tileIndices n).toList.Pairwise fun k k' =>
      Commute (Gate.push V (T k)).op (Gate.push V (T k')).op := (nodup_toList _).imp fun hne =>
    Gate.commute_push (Gate.commute (disjoint_tile hne)) V
  have e₂ : (ls.map (List.map fun k => Gate.push V (T k))).flatten =
      ls.flatten.map fun k => Gate.push V (T k) := (List.map_flatten ..).symm
  have hsuppT : ∀ k, (Gate.push V (T k)).supp = cone V.reverse (tile L n k) := fun k => rfl
  refine ⟨ls.map (List.map fun k => Gate.push V (T k)), ⟨by rw [List.length_map, h₁], fun m hm => ?_⟩,
    fun m hm => ?_, ?_, fun g hg => ?_⟩
  · obtain ⟨m₀, hm₀, rfl⟩ := List.mem_map.mp hm
    refine ⟨List.pairwise_map.mpr ((h₂ m₀ hm₀).1.imp fun hd => ?_), fun g hg => ?_⟩
    · rw [hsuppT, hsuppT]
      exact disjoint_of_subset_left (subset_nbhd _ r) (disjoint_of_subset_right (subset_nbhd _ r) hd)
    · obtain ⟨k, -, rfl⟩ := List.mem_map.mp hg
      exact GateCalculus.diamLE_mono ((hdiam k).nbhd ρ) (hcone k) (by omega)
  · obtain ⟨m₀, hm₀, rfl⟩ := List.mem_map.mp hm
    refine List.pairwise_map.mpr ((h₂ m₀ hm₀).1.imp fun hd => ?_)
    rwa [hsuppT, hsuppT]
  · rw [e₂, (h₄ _ hc).1, e₁]
    have := gprod_map_push V ((tileIndices n).toList.map T)
    rwa [List.map_map] at this
  · rw [e₂] at hg
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hg
    refine ⟨_, _, GateCalculus.supp_subset_of_mem_block hZ k, (hdiam k).mono (by omega), ?_, fun g hg => ?_,
      rfl⟩
    · rw [List.length_map]
      have g₁ : ((univ : Finset (Site L)).toList.filter fun x => tileIdx n x = k).length = #(tile L n k) := by
        rw [← List.countP_eq_length_filter, LocalStability.countP_toList]; rfl
      rw [g₁]
      obtain ⟨x, hx⟩ := exists_ball (hdiam k)
      refine (card_ball_le hx).trans (Nat.pow_le_pow_left ?_ 2)
      omega
    · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hg
      exact ⟨by rw [hs, card_singleton], hsize x⟩

end Layers

/-! ### Rounding of the thermal gates -/

/-- **Rounding of the thermal gates.** Every gate of the correction at the stage `j`, `r = G.len j ≤ ρ`, is within
`e^{-ρ^16}` of `1 + B` with an exact block of `B` at the scale `e^{-(c/2) r log r}`, `c = tailRate r₀`, and the cost
is polynomial in `ρ`. -/
theorem exists_thermal_round (q : ℕ) [NeZero q] (hq : 2 ≤ q) (r₀ : ℕ) : ∃ (C₀ : ℝ) (CT KT : ℕ), 1 ≤ C₀ ∧
    ∀ {L : ℕ} [NeZero L] {b : ℝ} {H : Interaction L q r₀ b} {G : Scales L r₀}, G.M = 10000 →
      C₀ * (1 + b) ≤ Real.log G.s → ∀ {j ρ F : ℕ}, j < G.p → G.len j ≤ ρ → 1 + b ≤ ρ → 1 ≤ F →
      ∀ g ∈ (G.lengthLayers H j).flatten, ∃ B, RndCond F (CT * (ρ + 1) ^ KT) (Real.exp (-(ρ : ℝ) ^ 16))
        (Real.exp (-(tailRate r₀ / 2 * (G.len j * Real.log (G.len j))))) g B := by
  obtain ⟨Cth, Kth, hth⟩ := exists_thermal_blocks q hq r₀ 10000
  obtain ⟨C₀', C₂, Cg, Kg, hC₀', hC₂, hlay⟩ := exists_blockGate_lengthLayers q hq r₀ 10000
    (C₁ := genConst) (c := tailRate r₀) (by linarith [one_le_genConst]) (tailRate_pos r₀)
  set cth : ℕ := ⌈(Cth : ℝ) * (4 + C₂) ^ Kth⌉₊ with hcth
  have htr := tailRate_pos r₀
  refine ⟨max (blockThreshold r₀) (max C₀' (2 / tailRate r₀ + 1)), Cg * (cth + 2) ^ Kg,
    (16 * Kth + 1) * Kg, le_max_of_le_left (one_le_blockThreshold r₀), ?_⟩
  intro L _ b H G hM hs j ρ F hj hjρ hbρ hF g hg
  have hb := H.strength_nonneg
  have hρ1 : (1 : ℝ) ≤ ρ := by linarith
  have hs₁ : blockThreshold r₀ * (1 + b) ≤ Real.log G.s :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)).trans hs
  have hs₂ : C₀' * (1 + b) ≤ Real.log G.s :=
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by linarith)).trans hs
  have hs₃ : 2 / tailRate r₀ + 1 ≤ Real.log G.s := by
    have h1 : (2 / tailRate r₀ + 1) * 1 ≤ max (blockThreshold r₀) (max C₀' (2 / tailRate r₀ + 1)) * (1 + b) :=
      mul_le_mul ((le_max_right _ _).trans (le_max_right _ _)) (by linarith) zero_le_one
        ((le_max_left _ _).trans' (by linarith [one_le_blockThreshold r₀]))
    linarith
  -- the accuracy of the inputs
  set δ := Real.exp (-((ρ : ℝ) ^ 16 + C₂ * (1 + b) * ρ)) with hδ
  have hδ0 : 0 < δ := Real.exp_pos _
  have hδ1 : δ ≤ 1 := Real.exp_le_one_iff.mpr (by
    have : 0 ≤ C₂ * (1 + b) * ρ := by positivity
    have : 0 ≤ (ρ : ℝ) ^ 16 := by positivity
    linarith)
  have hlog : Real.log (1 / δ) = (ρ : ℝ) ^ 16 + C₂ * (1 + b) * ρ := by
    rw [hδ, one_div, Real.log_inv, Real.log_exp, neg_neg]
  set Tin : ℕ := cth * (ρ + 1) ^ (16 * Kth) with hTin
  have hlen : (G.len j : ℝ) ≤ ρ := by exact_mod_cast hjρ
  have hTin' : Cth * (G.len j + (1 + b) + Real.log (1 / δ) + 1) ^ Kth ≤ Tin := by
    rw [hlog]
    have hR : (1 : ℝ) ≤ (ρ : ℝ) + 1 := by linarith
    have hR16 : (ρ : ℝ) ≤ ((ρ : ℝ) + 1) ^ 16 := by
      calc (ρ : ℝ) ≤ (ρ : ℝ) + 1 := by linarith
        _ ≤ ((ρ : ℝ) + 1) ^ 16 := le_self_pow₀ hR (by norm_num)
    have h1 : (ρ : ℝ) ^ 16 ≤ ((ρ : ℝ) + 1) ^ 16 := pow_le_pow_left₀ (by linarith) (by linarith) 16
    have h2 : C₂ * (1 + b) * ρ ≤ C₂ * ((ρ : ℝ) + 1) ^ 16 := by
      have : (1 + b) * (ρ : ℝ) ≤ ((ρ : ℝ) + 1) ^ 16 := by
        calc (1 + b) * (ρ : ℝ) ≤ (ρ : ℝ) * ρ := mul_le_mul_of_nonneg_right hbρ (by linarith)
          _ = (ρ : ℝ) ^ 2 := by ring
          _ ≤ ((ρ : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
          _ ≤ ((ρ : ℝ) + 1) ^ 16 := pow_le_pow_right₀ hR (by norm_num)
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left this hC₂
    have h3 : (1 : ℝ) ≤ ((ρ : ℝ) + 1) ^ 16 := one_le_pow₀ hR
    have h4 : (G.len j : ℝ) + (1 + b) + ((ρ : ℝ) ^ 16 + C₂ * (1 + b) * ρ) + 1 ≤
        (4 + C₂) * ((ρ : ℝ) + 1) ^ 16 := by nlinarith
    have h5 : (0 : ℝ) ≤ (G.len j : ℝ) + (1 + b) + ((ρ : ℝ) ^ 16 + C₂ * (1 + b) * ρ) + 1 := by positivity
    calc (Cth : ℝ) * ((G.len j : ℝ) + (1 + b) + ((ρ : ℝ) ^ 16 + C₂ * (1 + b) * ρ) + 1) ^ Kth
        ≤ Cth * ((4 + C₂) * ((ρ : ℝ) + 1) ^ 16) ^ Kth := by gcongr
      _ = Cth * (4 + C₂) ^ Kth * ((ρ : ℝ) + 1) ^ (16 * Kth) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ cth * ((ρ : ℝ) + 1) ^ (16 * Kth) := by gcongr; exact Nat.le_ceil _
      _ = (Tin : ℝ) := by rw [hTin]; push_cast; ring
  have hin := hth H G hM hs₁ hj hδ0 hδ1 hTin'
  have hB := hlay H G hM hs₂ hj hδ0.le (fun Z hZ _ => hin Z hZ) g hg
  obtain ⟨B, hB1, hB2⟩ := hB.op
  have hr1 : (1 : ℝ) ≤ G.len j := by exact_mod_cast G.len_pos j
  have hlogr : 2 / tailRate r₀ + 1 ≤ Real.log (G.len j) :=
    hs₃.trans (Real.log_le_log (by exact_mod_cast G.s_pos) (by exact_mod_cast G.s_le_len j))
  refine ⟨B, ⟨_, Real.exp_pos _, le_rfl, ?_, hB1.mono ?_ ?_⟩, hB2.trans ?_⟩
  · -- the scale is at most one half
    rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]]
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    have h1 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; linarith
    have h2 : 2 / tailRate r₀ ≤ G.len j * Real.log (G.len j) := by
      have : 0 ≤ 2 / tailRate r₀ := by positivity
      nlinarith
    have h3 : tailRate r₀ / 2 * (2 / tailRate r₀) = 1 := by field_simp
    nlinarith
  · -- the depth
    have h1 : Cg * (Tin + G.len j + 1) ^ Kg ≤ Cg * (cth + 2) ^ Kg * (ρ + 1) ^ ((16 * Kth + 1) * Kg) := by
      have h2 : Tin + G.len j + 1 ≤ (cth + 2) * (ρ + 1) ^ (16 * Kth + 1) := by
        have h3 : (ρ + 1) ^ (16 * Kth) ≤ (ρ + 1) ^ (16 * Kth + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have h4 : ρ + 1 ≤ (ρ + 1) ^ (16 * Kth + 1) := Nat.le_self_pow (by omega) _
        rw [hTin]
        nlinarith
      calc Cg * (Tin + G.len j + 1) ^ Kg ≤ Cg * ((cth + 2) * (ρ + 1) ^ (16 * Kth + 1)) ^ Kg :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _)
        _ = _ := by rw [mul_pow, ← pow_mul]; ring
    exact h1.trans (Nat.le_mul_of_pos_left _ (by omega))
  · -- the work
    have h2 : Tin + G.len j + 1 ≤ (cth + 2) * (ρ + 1) ^ (16 * Kth + 1) := by
      have h3 : (ρ + 1) ^ (16 * Kth) ≤ (ρ + 1) ^ (16 * Kth + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h4 : ρ + 1 ≤ (ρ + 1) ^ (16 * Kth + 1) := Nat.le_self_pow (by omega) _
      rw [hTin]
      nlinarith
    calc Cg * (Tin + G.len j + 1) ^ Kg ≤ Cg * ((cth + 2) * (ρ + 1) ^ (16 * Kth + 1)) ^ Kg :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _)
      _ = _ := by rw [mul_pow, ← pow_mul]; ring
  · -- the error
    rw [hδ, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have : C₂ * (1 + b) * (G.len j : ℝ) ≤ C₂ * (1 + b) * ρ :=
      mul_le_mul_of_nonneg_left hlen (by positivity)
    linarith

/-! ### The data of the gates of the rounded amplitude -/

section Qr
variable {V : Type} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]

/-- The approximate inverse of a gate of the rounded amplitude: the truncated Neumann series of order `J` if the gate
is within `1/2` of the identity, the exact inverse otherwise. -/
def Qr (J : ℕ) (g : Gate V q) : Op V q :=
  if ‖g.op - 1‖ ≤ 1 / 2 then neumann g.supp (restrict g.supp (g.op - 1)) J else g.inv

end Qr

/-- **The data of the gates of the rounded amplitude.** A gate that is rounded, or that is small enough for exact
synthesis, has exact blocks of `g'`, of `Qr J g'` and of the defect `g' Qr J g' - 1`, the latter at the scale
`2^{-J}`. -/
theorem exists_pair_data (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ C K : ℕ,
    ∀ {V : Type} [Fintype V] [DecidableEq V] {F T J : ℕ} {c₀ δ a₀ : ℝ} {g : Gate V q},
      1 ≤ F → 1 ≤ T → 1 ≤ c₀ →
      ((∃ B, RndCond F T δ a₀ g B) ∨ (synthDepth q (#g.supp + 1) ≤ F ∧ g.CostLE c₀)) →
      ExOn g.supp F (C * (#g.supp + J + T + 1) ^ K) (Real.exp c₀) (rnd F T δ a₀ g).op ∧
      ExOn g.supp F (C * (#g.supp + J + T + 1) ^ K) (Real.exp c₀) (Qr J (rnd F T δ a₀ g)) ∧
      ExOn g.supp F (C * (#g.supp + J + T + 1) ^ K) ((1 / 2) ^ J)
        ((rnd F T δ a₀ g).op * Qr J (rnd F T δ a₀ g) - 1) := by
  obtain ⟨Cn, Kn, hCn, hneu⟩ := exists_neumann q hq
  refine ⟨Cn + 1, Kn + 1, ?_⟩
  intro V _ _ F T J c₀ δ a₀ g hF hT hc₀ hg
  set N := #g.supp + J + T + 1 with hN
  have hN1 : 1 ≤ N := by omega
  have hbig : ∀ {M : ℕ}, M ≤ Cn * N ^ Kn + 1 → M ≤ (Cn + 1) * N ^ (Kn + 1) := fun {M} hM => by
    refine hM.trans ?_
    have h1 : N ^ Kn ≤ N ^ (Kn + 1) := Nat.pow_le_pow_right hN1 (Nat.le_succ _)
    have h2 : 1 ≤ N ^ (Kn + 1) := Nat.one_le_pow _ _ hN1
    nlinarith
  have he : (3 / 2 : ℝ) ≤ Real.exp c₀ := by
    have := Real.add_one_le_exp c₀; linarith
  have he2 : (2 : ℝ) ≤ Real.exp c₀ := by
    have := Real.add_one_le_exp c₀; linarith
  rcases rnd_cases F T δ a₀ g with ⟨hr, hno⟩ | ⟨B, hB, hr⟩
  · -- not rounded: exact synthesis
    obtain ⟨hsyn, hcost⟩ := hg.resolve_left hno
    rw [hr]
    by_cases hsmall : ‖g.op - 1‖ ≤ 1 / 2
    · have hQ : Qr J g = neumann g.supp (restrict g.supp (g.op - 1)) J := if_pos hsmall
      rw [hQ]
      have hB1 : HasBlock (F * 1) 1 (1 / 2) (restrict g.supp (g.op - 1)) := by
        have h := HasBlock.of_norm_le hq (SupportedOn.univ (restrict g.supp (g.op - 1))) (by norm_num : (0 : ℝ) < 1 / 2)
          ((norm_restrict_le _ _).trans hsmall)
        rw [card_univ, Fintype.card_coe] at h
        exact h.mono (by rw [mul_one]; exact hsyn) le_rfl
      obtain ⟨h1, h2, h3⟩ := hneu (J := J) hF (by norm_num) le_rfl hB1
      have e : 1 + embed g.supp (restrict g.supp (g.op - 1)) = g.op := by
        rw [embed_restrict (g.supp_op.sub (SupportedOn.one _))]; abel
      rw [e] at h1 h3
      have hcost : Cn * (#g.supp + J + 1 + 1) ^ Kn + 1 ≤ Cn * N ^ Kn + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) _
      refine ⟨(h1.mono_scale hq hF (by linarith)).mono (hbig hcost),
        (h2.mono_scale hq hF he2).mono (hbig hcost), (h3.mono (Nat.le_succ _)).mono (hbig hcost)⟩
    · have hQ : Qr J g = g.inv := if_neg hsmall
      rw [hQ]
      obtain ⟨h1, h2, h3⟩ := synth_data hq (ε := (1 / 2) ^ J) hsyn hcost (by positivity)
      have hcost : 1 ≤ (Cn + 1) * N ^ (Kn + 1) := Nat.mul_pos (by omega) (Nat.one_le_pow _ _ hN1)
      exact ⟨h1.mono hcost, h2.mono hcost, h3.mono hcost⟩
  · -- rounded: the truncated Neumann series
    obtain ⟨a, ha0, -, ha2, hBa⟩ := hB.1
    rw [hr]
    have hop : (oneAddGate g.supp B hB.norm_lt).op - 1 = embed g.supp B := by
      rw [oneAddGate_op]; abel
    have hsmall : ‖(oneAddGate g.supp B hB.norm_lt).op - 1‖ ≤ 1 / 2 := by
      rw [hop, norm_embed]; exact hBa.norm_le.trans ha2
    have hQ : Qr J (oneAddGate g.supp B hB.norm_lt) = neumann g.supp B J := by
      rw [Qr, if_pos hsmall, hop, oneAddGate_supp, restrict_embed]
    rw [hQ, oneAddGate_op]
    obtain ⟨h1, h2, h3⟩ := hneu (J := J) hF ha0 ha2 hBa
    have hcost : Cn * (#g.supp + J + T + 1) ^ Kn + 1 ≤ Cn * N ^ Kn + 1 := le_rfl
    refine ⟨(h1.mono_scale hq hF (by linarith)).mono (hbig hcost), (h2.mono_scale hq hF he2).mono (hbig hcost),
      (h3.mono_scale hq hF (pow_le_pow_left₀ ha0.le ha2 J)).mono (hbig hcost)⟩

/-! ### The numbers -/

/-- The scale of `R` for the repair gates. -/
theorem r_scale_le {ρ m : ℕ} {Pc : ℝ} (hPc : 1 ≤ Pc) (hρ : 2 * (1 + 3 * Pc) ≤ (ρ : ℝ))
    (hm : (m : ℝ) ≤ Pc * (ρ : ℝ) ^ 6) :
    ((m : ℝ) + 1) * (1 / 2 : ℝ) ^ (ρ ^ 12) * (Real.exp ((ρ : ℝ) ^ 4) ^ m) ^ 2 ≤ Real.exp (-(ρ : ℝ) ^ 2) := by
  have hρ1 : (1 : ℝ) ≤ ρ := by linarith
  have h1 : (m : ℝ) + 1 ≤ Real.exp m := Real.add_one_le_exp _
  have h2 : (1 / 2 : ℝ) ^ (ρ ^ 12) ≤ Real.exp (-((ρ : ℝ) ^ 12 / 2)) := by
    have := ThermalBlocks.half_pow_le (ρ ^ 12)
    push_cast at this
    exact this
  have h3 : (Real.exp ((ρ : ℝ) ^ 4) ^ m) ^ 2 = Real.exp (2 * m * (ρ : ℝ) ^ 4) := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [h3]
  calc ((m : ℝ) + 1) * (1 / 2 : ℝ) ^ (ρ ^ 12) * Real.exp (2 * m * (ρ : ℝ) ^ 4)
      ≤ Real.exp m * Real.exp (-((ρ : ℝ) ^ 12 / 2)) * Real.exp (2 * m * (ρ : ℝ) ^ 4) := by gcongr
    _ = Real.exp (m - (ρ : ℝ) ^ 12 / 2 + 2 * m * (ρ : ℝ) ^ 4) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-(ρ : ℝ) ^ 2) := by
        refine Real.exp_le_exp.mpr ?_
        have h4 : (ρ : ℝ) ^ 2 ≤ (ρ : ℝ) ^ 10 := pow_le_pow_right₀ hρ1 (by norm_num)
        have h5 : (1 : ℝ) ≤ (ρ : ℝ) ^ 4 := one_le_pow₀ hρ1
        have h6 : (m : ℝ) * (1 + 2 * (ρ : ℝ) ^ 4) ≤ Pc * (ρ : ℝ) ^ 6 * (3 * (ρ : ℝ) ^ 4) :=
          mul_le_mul hm (by linarith) (by positivity) (by positivity)
        have h7 : 2 * (1 + 3 * Pc) ≤ (ρ : ℝ) ^ 2 := hρ.trans (by nlinarith)
        have h8 : (ρ : ℝ) ^ 12 = (ρ : ℝ) ^ 2 * (ρ : ℝ) ^ 10 := by ring
        have h9 : Pc * (ρ : ℝ) ^ 6 * (3 * (ρ : ℝ) ^ 4) = 3 * Pc * (ρ : ℝ) ^ 10 := by ring
        have h10 : 0 ≤ (ρ : ℝ) ^ 10 := by positivity
        nlinarith

/-- The cost of the exact data of a repair gate, as a function of `ρ`. -/
def repairCost (q C CT KT Cd Kd Cp Kp Cgr Kgr ρ : ℕ) : ℕ :=
  Cp * ((10 * (C * ρ) + 1) ^ 2 + 2 * ((10 * (C * ρ) + 1) ^ 2 * ρ ^ 4 + 1) ^ 2 *
    (Cd * ((2 * (C * ρ) + 1) ^ 2 + ρ ^ 12 + (CT * (ρ + 1) ^ KT + 1) + 1) ^ Kd +
      Cgr * (synthDepth q 2 + (8 * (C * ρ) + 1) ^ 2 + (8 * (C * ρ) + 1) ^ 2 + 1) ^ Kgr + 1)) ^ Kp + 1

theorem poly_repairCost (q C CT KT Cd Kd Cp Kp Cgr Kgr : ℕ) :
    ThermalBlocks.Poly (repairCost q C CT KT Cd Kd Cp Kp Cgr Kgr) := by
  open ThermalBlocks.Poly in
  have hCρ : ThermalBlocks.Poly fun ρ => C * ρ := (const C).mul id
  have h10 := (((const 10).mul hCρ).add (const 1)).pow 2
  have h2 := (((const 2).mul hCρ).add (const 1)).pow 2
  have h8 := (((const 8).mul hCρ).add (const 1)).pow 2
  have hT0 := ((const CT).mul ((id.add (const 1)).pow KT)).add (const 1)
  have hd := (const Cd).mul ((((h2.add (id.pow 12)).add hT0).add (const 1)).pow Kd)
  have hk := (const Cgr).mul (((((const (synthDepth q 2)).add h8).add h8).add (const 1)).pow Kgr)
  exact ((const Cp).mul ((h10.add (((const 2).mul (((h10.mul (id.pow 4)).add (const 1)).pow 2)).mul
    ((hd.add hk).add (const 1)))).pow Kp)).add (const 1)

theorem RndCond.half {V : Type} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {F T T' : ℕ} {δ a₀ : ℝ}
    {g : Gate V q} {B : Op g.supp q} (h : RndCond F T δ a₀ g B) (hT : T ≤ T') : RndCond F T' δ (1 / 2) g B := by
  obtain ⟨⟨a, h0, -, h2, hB⟩, h3⟩ := h
  exact ⟨⟨a, h0, h2, h2, hB.mono (Nat.mul_le_mul_left F hT) hT⟩, h3⟩

/-! ### Lemma 35 with exact data -/

/-- **Lemma 35 with exact data, with separated layers.** `ExactRepairStatement` with a separation `r` of the gates
inside each layer of the repair. -/
theorem exact_repair_sep (q r₀ : ℕ) [NeZero q] (hq : 2 ≤ q) (C₁ : ℕ) (c₁ : ℝ) (C : ℕ) (hC₁ : 1 ≤ C₁)
    (hc₁ : 0 < c₁) (hC : 768 * C₁ ≤ C) : ∃ (C₀ : ℝ) (P X₀ : ℕ), 1 ≤ C₀ ∧
    ∀ {L : ℕ} [NeZero L] {b : ℝ} {G : Scales L r₀} {H : Interaction L q r₀ b}, G.M = 10000 →
      Facts C₁ c₁ G H → C₀ * (1 + b) ≤ Real.log G.s →
      ∀ {n X ρ F : ℕ} (r : ℕ) {κ : Type} [Fintype κ] {c : κ → ℝ} {ϱ : κ → Op (Site L) q}
        {D : κ → List (Gate (Site L) q)},
        X₀ ≤ X → X ≤ ρ → n ≤ G.p → G.s ≤ X → (∀ j < n, G.len j ≤ X) → 1 + b ≤ X →
        synthDepth q ((2 * (C₁ * G.s) + 1) ^ 2 + 1) ≤ F →
        (∀ z, WeakProduct (C * ρ) (ρ ^ 4) (Real.exp (-(ρ : ℝ) ^ 14)) (D z)) →
        ampProd G H n * (ampProd G H n)ᴴ = ∑ z, (c z : ℂ) • ϱ z →
        ∃ (Y : Type) (_ : Fintype Y) (w : κ → Y → ℝ) (Hs : Y → List (List (Gate (Site L) q))),
          (∀ z y, 0 < w z y) ∧
          ampProd G H n * (ampProd G H n)ᴴ = ∑ z, ∑ y, ((c z * w z y : ℝ) : ℂ) •
            (gprod (Hs y).flatten * (gprod (D z) * ϱ z * (gprod (D z))ᴴ) * (gprod (Hs y).flatten)ᴴ) ∧
          ∀ y, Layered (9 * (7 + 2 * r / (C * ρ)) ^ 2 + 1) (6 * (C * ρ)) (Hs y) ∧
            (∀ m ∈ Hs y, m.Pairwise fun g h => Disjoint (nbhd g.supp r) (nbhd h.supp r)) ∧
            ∀ g ∈ (Hs y).flatten, g.size ≤ Real.exp (-(ρ : ℝ) ^ 2) ∧
              ExactData F (P * (ρ + 1) ^ P) (Real.exp (-(ρ : ℝ) ^ 2)) g := by
  classical
  obtain ⟨C₀, CT, KT, hC₀, hround⟩ := exists_thermal_round q hq r₀
  obtain ⟨Cd, Kd, hdata⟩ := exists_pair_data q hq
  obtain ⟨Cp, Kp, -, -, hpush⟩ := exists_push_pair q hq
  obtain ⟨Cgr, Kgr, hgr⟩ := BlockGate.exists_group_uniform.{0} q hq
  obtain ⟨Cf, Kf, hCf⟩ := poly_repairCost q C CT KT Cd Kd Cp Kp Cgr Kgr
  have hC1 : 1 ≤ C := le_trans (by omega) hC
  set Pc : ℝ := (((10 * C + 1) ^ 2 : ℕ) : ℝ) with hPc
  have hP1 : 1 ≤ Pc := by rw [hPc]; exact_mod_cast Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hk := one_le_stabilityConst q
  refine ⟨C₀, max Cf Kf + 1, ⌈Pc * (stabilityConst q + 30006) + 2⌉₊ + 512 + C₁ + ⌈2 * (1 + 3 * Pc)⌉₊, hC₀, ?_⟩
  intro L _ b G H hM hF hs n X ρ F r κ _ c ϱ D hX hXρ hn hsX hlen hbX hFs hD hsum
  have hb := H.strength_nonneg
  have hF1 : 1 ≤ F := (one_le_synthDepth q _).trans hFs
  have hX512 : 512 ≤ X := by omega
  have hC1X : C₁ + 1 ≤ X := by omega
  have hρ1 : 1 ≤ ρ := by omega
  have hρr : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ1
  have hXρr : (X : ℝ) ≤ ρ := by exact_mod_cast hXρ
  have hx : Pc * (stabilityConst q + 30006) + 2 ≤ (ρ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show _ ≤ ρ by omega))
  have hρP : 2 * (1 + 3 * Pc) ≤ (ρ : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (show _ ≤ ρ by omega))
  -- the amplitude and its common bounds
  set V := (ampLayers G H n).flatten with hVdef
  have hVX := hF.commonAmplitude hc₁.le hn hsX hlen hX512 hC1X hbX
  have hrad : 768 * C₁ * X ≤ C * ρ := Nat.mul_le_mul hC hXρ
  have hV : CommonAmplitude (C * ρ) (ρ ^ 4) ((ρ : ℝ) ^ 4) V :=
    ⟨fun Z => (hVX.cone_subset Z).trans (nbhd_mono Subset.rfl hrad),
      fun Z => (hVX.cone_reverse_subset Z).trans (nbhd_mono Subset.rfl hrad),
      fun x => (hVX.count x).trans (Nat.pow_le_pow_left hXρ 4),
      fun g hg => (hVX.cost g hg).mono (pow_le_pow_left₀ (by positivity) hXρr 4)⟩
  -- the rounding
  set δ₀ := Real.exp (-(ρ : ℝ) ^ 16) with hδ₀
  set T₀ := CT * (ρ + 1) ^ KT + 1 with hT₀
  set J := ρ ^ 12 with hJ
  set rd : Gate (Site L) q → Gate (Site L) q := rnd F T₀ δ₀ (1 / 2 : ℝ) with hrd
  set V' := V.map rd with hV'def
  have hclass : ∀ g ∈ V, (∃ B, RndCond F T₀ δ₀ (1 / 2) g B) ∨
      (synthDepth q (#g.supp + 1) ≤ F ∧ g.CostLE ((ρ : ℝ) ^ 4)) := fun g hg => by
    rcases mem_ampLayers G H hg with hg' | ⟨j, hj, hg'⟩
    · refine Or.inr ⟨(synthDepth_mono ?_).trans hFs, (hF.init_cost g hg').mono ?_⟩
      · have h2 := GateBlocks.card_le_of_diamLE (hF.init.diamLE hg')
        omega
      · have h1 : (C₁ : ℝ) ≤ ρ := by exact_mod_cast (show C₁ ≤ ρ by omega)
        have h2 : (1 + b) ≤ ρ := by linarith
        have h3 : (G.s : ℝ) ≤ ρ := by exact_mod_cast hsX.trans hXρ
        have h4 : (0 : ℝ) ≤ G.s := Nat.cast_nonneg _
        calc (C₁ : ℝ) * (1 + b) * (G.s : ℝ) ^ 2 ≤ ρ * ρ * (ρ : ℝ) ^ 2 := by gcongr
          _ = (ρ : ℝ) ^ 4 := by ring
    · obtain ⟨B, hB⟩ := hround hM hs (j := j) (ρ := ρ) (F := F) (hj.trans_le hn) ((hlen j hj).trans hXρ)
        (by linarith) hF1 g hg'
      exact Or.inl ⟨B, hB.half (Nat.le_succ _)⟩
  -- the approximation
  have hε1 : Real.exp (-(ρ : ℝ) ^ 14) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_nonpos]; positivity
  have hδε : δ₀ ≤ Real.exp (-(ρ : ℝ) ^ 14) := Real.exp_le_exp.mpr (neg_le_neg
    (pow_le_pow_right₀ hρr (by norm_num)))
  have hδε' : 2 * δ₀ * Real.exp ((ρ : ℝ) ^ 4) ≤ Real.exp (-(ρ : ℝ) ^ 14) := by
    rw [hδ₀, mul_assoc, ← Real.exp_add]
    have h1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc 2 * Real.exp (-(ρ : ℝ) ^ 16 + (ρ : ℝ) ^ 4) ≤ Real.exp 1 * Real.exp (-(ρ : ℝ) ^ 16 + (ρ : ℝ) ^ 4) := by
          gcongr
      _ = Real.exp (1 + (-(ρ : ℝ) ^ 16 + (ρ : ℝ) ^ 4)) := by rw [← Real.exp_add]
      _ ≤ Real.exp (-(ρ : ℝ) ^ 14) := by
          refine Real.exp_le_exp.mpr ?_
          have h2 : (ρ : ℝ) ^ 4 ≤ (ρ : ℝ) ^ 14 := pow_le_pow_right₀ hρr (by norm_num)
          have h3 : (ρ : ℝ) ^ 16 = (ρ : ℝ) ^ 2 * (ρ : ℝ) ^ 14 := by ring
          have h4 : (ρ : ℝ) ^ 2 ≥ 4 := by nlinarith
          have h5 : (1 : ℝ) ≤ (ρ : ℝ) ^ 14 := one_le_pow₀ hρr
          nlinarith
  have hV' : List.Forall₂ (Gate.Approx (Real.exp (-(ρ : ℝ) ^ 14))) V V' := by
    rw [hV'def, List.forall₂_map_right_iff]
    refine List.forall₂_same.mpr fun g hg => ?_
    obtain ⟨h1, h2⟩ := norm_rnd_sub_le (F := F) (T := T₀) (a₀ := (1 / 2 : ℝ)) (Real.exp_pos _).le g
    refine ⟨rnd_supp _ _ _ _ g, h1.trans hδε, h2.trans ?_⟩
    exact (mul_le_mul_of_nonneg_left (hV.cost g hg).2 (by positivity)).trans hδε'
  -- the numbers, as in `data_repair`
  set ρr := C * ρ with hρrdef
  set N := ρ ^ 4 with hN
  have hNr : ((N : ℕ) : ℝ) = (ρ : ℝ) ^ 4 := by rw [hN]; push_cast; rfl
  have hρr1 : 1 ≤ ρr := Nat.mul_pos hC1 hρ1
  have hN1 : 1 ≤ N := Nat.one_le_pow _ _ hρ1
  have sq : ∀ m ≤ 10, (m * ρr + 1) ^ 2 ≤ (10 * C + 1) ^ 2 * ρ ^ 2 := fun m hm => by
    rw [← mul_pow]
    refine Nat.pow_le_pow_left ?_ 2
    calc m * ρr + 1 ≤ 10 * ρr + 1 := by gcongr
      _ = 10 * C * ρ + 1 := by rw [hρrdef]; ring
      _ ≤ (10 * C + 1) * ρ := by nlinarith
  have sqr : ∀ m ≤ 10, (((m * ρr + 1) ^ 2 : ℕ) : ℝ) ≤ Pc * (ρ : ℝ) ^ 2 := fun m hm => by
    rw [hPc]; exact_mod_cast sq m hm
  have sqN : ∀ m ≤ 10, (((m * ρr + 1) ^ 2 * N : ℕ) : ℝ) ≤ Pc * (ρ : ℝ) ^ 2 * (ρ : ℝ) ^ 4 := fun m hm => by
    rw [Nat.cast_mul, hNr]; exact mul_le_mul_of_nonneg_right (sqr m hm) (by positivity)
  have hd : (((6 * ρr + 1) ^ 2 * (3 * N) + 2 : ℕ) : ℝ) ≤ 5 * (Pc * (ρ : ℝ) ^ 2 * (ρ : ℝ) ^ 4) := by
    have h₁ := sqN 6 (by norm_num)
    have h₂ : (1 : ℝ) ≤ ((6 * ρr + 1) ^ 2 * N : ℕ) := by
      exact_mod_cast Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) hN1
    have h₃ : (((6 * ρr + 1) ^ 2 * (3 * N) + 2 : ℕ) : ℝ) = 3 * ((6 * ρr + 1) ^ 2 * N : ℕ) + 2 := by
      push_cast; ring
    rw [h₃]; linarith
  have e₁ : ((ρ : ℝ) ^ 4) ^ 2 * (ρ : ℝ) ^ 6 = (ρ : ℝ) ^ 14 := by ring
  have hb4 : (1 : ℝ) ≤ (ρ : ℝ) ^ 4 := one_le_pow₀ hρr
  obtain ⟨n₁, n₂, n₃, n₄, n₅⟩ := numerics hb4 hP1 hk hx (Nat.cast_nonneg ((8 * ρr + 1) ^ 2))
    (sqr 8 (by norm_num))
    (Nat.cast_nonneg ((10 * ρr + 1) ^ 2 * N)) (sqN 10 le_rfl) (sqN 4 (by norm_num))
    (by exact_mod_cast Nat.succ_pos _) hd (n := (4 * ρr + 1) ^ 2) (sqr 4 (by norm_num))
  rw [e₁] at n₄ n₅
  set t := Real.exp (-(((ρ : ℝ) ^ 4) ^ 2 * (ρ : ℝ) ^ 3)) with ht
  have ht0 : 0 < t := Real.exp_pos _
  have hK : (0 : ℝ) ≤ (ρ : ℝ) ^ 4 := by positivity
  obtain ⟨w, hw, hres⟩ := exists_weights hV hK (Real.exp_pos _).le hε1 hV' hD hsum ht0 (by linarith) n₄ n₅
  have hVa := hV.approx hK hε1 hV'
  choose Hs h₁ h₂ h₃ h₄ using fun y => exists_repairLayers_sep hρr1 r hVa ht0.le n₁ y
  refine ⟨Site L → NoiseIndex q, inferInstance, w, Hs, hw, ?_, fun y => ⟨h₁ y, h₂ y, fun g hg => ⟨?_, ?_⟩⟩⟩
  · simp only [h₃]; exact hres
  · -- the size
    have h₅ := (h₄ y g hg).size_le hVa (by linarith) ht0.le n₂
    refine h₅.trans (le_trans ?_ n₃)
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ ht0.le) (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
  · -- the exact data
    obtain ⟨B, l, hl, hB, hlen', hg1, rfl⟩ := h₄ y g hg
    set k := Gate.group B l hl with hkdef
    have hkB : k.supp = B := rfl
    obtain ⟨x, hx⟩ := exists_ball hB
    set nk := (8 * ρr + 1) ^ 2 with hnk
    have hcardB : #B ≤ nk := (card_ball_le hx).trans (le_of_eq (by rw [hnk]; ring))
    -- the group of one-site gates
    have hgl : ∀ g' ∈ l, BlockGate (synthDepth q 2 + nk) 0 (9 * t) g' := fun g' hg' => by
      have h₃ := BlockGate.of_size_le hq (hg1 g' hg').1 (by positivity : (0 : ℝ) < 9 * t) (hg1 g' hg').2
      exact ⟨h₃.card_le.trans (Nat.le_add_right _ _), h₃.op.mono (Nat.le_add_right _ _) le_rfl,
        h₃.inv.mono (Nat.le_add_right _ _) le_rfl⟩
    have hk0 := hgr hl (T := synthDepth q 2 + nk) (n := nk) (a := 9 * t) (δ := 0) hgl
      (hcardB.trans (Nat.le_add_left _ _)) hlen' (Nat.one_le_pow _ _ (Nat.succ_pos _)) (by positivity) le_rfl
      (by rw [add_zero]; exact n₂)
    set Tk := Cgr * (synthDepth q 2 + nk + nk + 1) ^ Kgr with hTk
    obtain ⟨Bk, hBk1, hBk2⟩ := hk0.op
    have hBk3 : Bk = restrict k.supp (k.op - 1) := by
      rw [mul_zero] at hBk2
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hBk2)
    have hk : ExOn k.supp F Tk (3 * nk * (9 * t)) (k.op - 1) :=
      ⟨Bk, hBk1.mono (Nat.le_mul_of_pos_left _ hF1) le_rfl,
        by rw [hBk3, embed_restrict (k.supp_op.sub (SupportedOn.one _))]⟩
    -- the data of the gates of the rounded amplitude
    set Td := Cd * ((2 * ρr + 1) ^ 2 + J + T₀ + 1) ^ Kd with hTd
    have hdat : ∀ g' ∈ hit V'.reverse k.supp, 1 ≤ Real.exp ((ρ : ℝ) ^ 4) ∧
        ExOn g'.supp F Td (Real.exp ((ρ : ℝ) ^ 4)) g'.op ∧ ExOn g'.supp F Td (Real.exp ((ρ : ℝ) ^ 4)) (Qr J g') ∧
        ExOn g'.supp F Td ((1 / 2) ^ J) (g'.op * Qr J g' - 1) := fun g' hg' => by
      have hg'V : g' ∈ V' := List.mem_reverse.mp (mem_of_mem_hit hg')
      obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg'V
      obtain ⟨d1, d2, d3⟩ := hdata (J := J) (c₀ := (ρ : ℝ) ^ 4) hF1 (by omega : 1 ≤ T₀) hb4 (hclass g₀ hg₀)
      have hsupp : (rd g₀).supp = g₀.supp := rnd_supp _ _ _ _ g₀
      have hcost : Cd * (#g₀.supp + J + T₀ + 1) ^ Kd ≤ Td := by
        have := GateBlocks.card_le_of_diamLE (hV.diam hg₀)
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      rw [hsupp]
      exact ⟨Real.one_le_exp hK, d1.mono hcost, d2.mono hcost, d3.mono hcost⟩
    obtain ⟨Y, R, hY, hR, hYR⟩ := hpush (α := fun _ => Real.exp ((ρ : ℝ) ^ 4)) (ε := (1 / 2) ^ J) (Qr J)
      (l := V') (k := k) hF1 (by positivity) hdat hk
    -- the counts
    set m := (hit V'.reverse k.supp).length with hm
    have hπ : ((hit V'.reverse k.supp).map fun _ => Real.exp ((ρ : ℝ) ^ 4)).prod = Real.exp ((ρ : ℝ) ^ 4) ^ m := by
      rw [List.map_const', List.prod_replicate]
    have hm1 : m ≤ (10 * ρr + 1) ^ 2 * N := by
      have h1 := hVa.reverse.length_hit_le (Z := k.supp) hx
      rwa [show 2 * (4 * ρr + ρr) + 1 = 10 * ρr + 1 by ring] at h1
    have hcone : #(cone V'.reverse k.supp) ≤ (10 * ρr + 1) ^ 2 := by
      have h1 : cone V'.reverse k.supp ⊆ nbhd {x} (4 * ρr + ρr) :=
        (hVa.cone_reverse_subset _).trans (nbhd_ball hx)
      exact (card_ball_le h1).trans (le_of_eq (by ring))
    rw [hπ] at hY hR
    -- the scales
    have hmr : (m : ℝ) ≤ (((10 * ρr + 1) ^ 2 * N : ℕ) : ℝ) := by exact_mod_cast hm1
    have hscaleY : (Real.exp ((ρ : ℝ) ^ 4) ^ m) ^ 2 * (3 * nk * (9 * t)) ≤ Real.exp (-(ρ : ℝ) ^ 2) := by
      refine le_trans ?_ n₃
      set M : ℝ := (((10 * ρr + 1) ^ 2 * N : ℕ) : ℝ) with hMdef
      have h1 : (Real.exp ((ρ : ℝ) ^ 4) ^ m) ^ 2 ≤ Real.exp (2 * (M * ((ρ : ℝ) ^ 4 + 1))) := by
        rw [← pow_mul, ← Real.exp_nat_mul]
        refine Real.exp_le_exp.mpr ?_
        have h2 : (m : ℝ) * (ρ : ℝ) ^ 4 ≤ M * ((ρ : ℝ) ^ 4 + 1) :=
          mul_le_mul hmr (by linarith) (by positivity) (Nat.cast_nonneg _)
        have e : (((m * 2 : ℕ) : ℝ) * (ρ : ℝ) ^ 4) = 2 * ((m : ℝ) * (ρ : ℝ) ^ 4) := by push_cast; ring
        rw [e]
        linarith
      have h3 : (0 : ℝ) ≤ 3 * (nk : ℝ) * (9 * t) :=
        mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (mul_nonneg (by norm_num) ht0.le)
      calc (Real.exp ((ρ : ℝ) ^ 4) ^ m) ^ 2 * (3 * nk * (9 * t))
          ≤ Real.exp (2 * (M * ((ρ : ℝ) ^ 4 + 1))) * (3 * nk * (9 * t)) := mul_le_mul_of_nonneg_right h1 h3
        _ = 27 * (nk : ℝ) * t * Real.exp (2 * (M * ((ρ : ℝ) ^ 4 + 1))) := by ring
    have hscaleR : ((m : ℝ) + 1) * (1 / 2) ^ J * (Real.exp ((ρ : ℝ) ^ 4) ^ m) ^ 2 ≤ Real.exp (-(ρ : ℝ) ^ 2) := by
      refine r_scale_le hP1 hρP (hmr.trans ?_)
      have := sqN 10 le_rfl
      have e : Pc * (ρ : ℝ) ^ 2 * (ρ : ℝ) ^ 4 = Pc * (ρ : ℝ) ^ 6 := by ring
      rwa [e] at this
    have hexp1 : Real.exp (-(ρ : ℝ) ^ 2) < 1 := by
      rw [Real.exp_lt_one_iff, neg_lt_zero]; positivity
    -- the cost
    have hcost : Cp * (#(cone V'.reverse k.supp) + 2 * (m + 1) ^ 2 * (Td + Tk + 1)) ^ Kp + 1 ≤
        (max Cf Kf + 1) * (ρ + 1) ^ (max Cf Kf + 1) := by
      have h1 : Cp * (#(cone V'.reverse k.supp) + 2 * (m + 1) ^ 2 * (Td + Tk + 1)) ^ Kp + 1 ≤
          repairCost q C CT KT Cd Kd Cp Kp Cgr Kgr ρ := by
        unfold repairCost
        refine Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)) _
        exact Nat.add_le_add hcone (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
          (Nat.add_le_add_right hm1 _) _)) le_rfl)
      refine h1.trans ((hCf ρ).trans ?_)
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
    have hY' := (hY.mono_scale hq hF1 hscaleY).mono hcost
    have hR' := (hR.mono_scale hq hF1 hscaleR).mono hcost
    exact exactData_of (g := Gate.push V' k) hY' hR' hexp1 (hYR (hR'.norm_le.trans_lt hexp1))

/-- **Lemma 35 with exact data (part D).** -/
theorem exact_repair (q r₀ : ℕ) [NeZero q] (hq : 2 ≤ q) : ExactRepairStatement q r₀ := by
  intro C₁ c₁ C hC₁ hc₁ hC
  obtain ⟨C₀, P, X₀, hC₀, h⟩ := exact_repair_sep q r₀ hq C₁ c₁ C hC₁ hc₁ hC
  refine ⟨C₀, P, X₀, hC₀, fun {L} _ {b G H} hM hF hs {n X ρ F κ} _ {c ϱ D} hX hXρ hn hsX hlen hbX hFs hD hsum =>
    ?_⟩
  obtain ⟨Y, _, w, Hs, hw, heq, hH⟩ := h hM hF hs 0 hX hXρ hn hsX hlen hbX hFs hD hsum
  refine ⟨Y, inferInstance, w, Hs, hw, heq, fun y => ?_⟩
  obtain ⟨h1, -, h3⟩ := hH y
  have e : 9 * (7 + 2 * 0 / (C * ρ)) ^ 2 + 1 = 442 := by simp
  rw [e] at h1
  exact ⟨h1, h3⟩

end ExactRoom

end GibbsDepth
