import GibbsDepth.ExactRoomFrame

/-!
# Making room with exact data (part H2 of the change of scale with circuits)

Lemmas for `RoomStatement q r₀` (ScaleCircuits.lean): Lemma 25 and Section 17.4 for a resolution with circuits,
with exact data for all weak gates at the new length. The statement itself is NOT proved yet: the lemmas below
cover its steps, and the assembly is missing.

**The plan of the proof.**
1. Lemma 25 with the exact amplitude `V` through `y` (`noisy_resolution_explicit`): noise gates `V K_x V⁻¹`.
2. The thermal corrections between `y` and `X` are put at the output.
3. Rounding once at the accuracy `e^{-X^16}`: the thermal gates of the branch (`rnd` at the scale of their stage), the
   amplitude `V' = rnd V`, and the noise gates `V' K_x V'⁻¹`.
4. The change from the exact to the rounded branch is `D = (R_T ++ L).map (push T)`, a product of local weak changes
   (`change_identity`, `change_weakProduct`), with `R_T` the ratios of the thermal gates and `L = V' (K R K⁻¹ R⁻¹) V'⁻¹`,
   `R = V'⁻¹ V` the ratios of the amplitude.
5. One repair, `exact_repair_sep` at the scale `X`, with layers separated by the range of the frame.
6. The frame is moved to the left (`branch_weakForm_explicit`), and every weak gate has exact data: repair gates and
   noise gates in the form `y (1 + r)⁻¹`, rounded thermal gates with `r = 0`, the old weak gates as given, all conjugated
   by the circuits of the frame.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
open Blocks WordPhase GateBlocks DataRepair ThermalBlocks Restoration LengthSteps MakingRoom

namespace ExactRoom

/-! ### A common amplitude has local costs -/

theorem CommonAmplitude.localCost {L q : ℕ} [NeZero L] {ρ N : ℕ} {K : ℝ} {l : List (Gate (Site L) q)}
    (h : CommonAmplitude ρ N K l) (hK : 0 ≤ K) : LocalCost ρ ((((2 * ρ + 1) ^ 2 * N : ℕ) : ℝ) * K) l where
  cone_subset := h.cone_subset
  cone_reverse_subset := h.cone_reverse_subset
  cost := by
    refine ⟨fun _ => K, fun g hg => ⟨hK, h.cost g hg⟩, fun Z hZ => ?_⟩
    rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hK
    have h1 := countP_meet_le (S := Gate.supp) h.count Z
    rw [List.countP_eq_length_filter] at h1
    have h2 := GateBlocks.card_le_of_diamLE hZ
    exact_mod_cast h1.trans ((Nat.mul_le_mul_right _ h2).trans (le_of_eq (by ring)))

/-! ### The change from the exact to the rounded branch -/

section Change
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- **The algebra of the change.** For the thermal pairs `(g, g')` and the amplitude pairs `(g, g')` (exact, rounded),
and one-site gates `Kl`, the product of the change list times the exact thermal product and the exact noise is the
rounded thermal product times the rounded noise. -/
theorem change_identity (Tp Vp : List (Gate V q × Gate V q)) (Kl : List (Gate V q)) :
    gprod ((DataRepair.ratioList Prod.fst Prod.snd Tp ++
        ((DataRepair.ratioList Prod.snd Prod.fst Vp).map (Gate.push Kl) ++
          (DataRepair.ratioList Prod.snd Prod.fst Vp).reverse.map Gate.symm).map
          (Gate.push (Vp.map Prod.snd))).map (Gate.push (Tp.map Prod.fst))) *
      (gprod (Tp.map Prod.fst) * gprod (Kl.map (Gate.push (Vp.map Prod.fst)))) =
    gprod (Tp.map Prod.snd) * gprod (Kl.map (Gate.push (Vp.map Prod.snd))) := by
  set RT := DataRepair.ratioList Prod.fst Prod.snd Tp
  set RV := DataRepair.ratioList Prod.snd Prod.fst Vp
  have e1 : gprod (Tp.map Prod.snd) = gprod (Tp.map Prod.fst) * gprod RT := DataRepair.gprod_ratioList _ _ _
  have e2 : gprod (Vp.map Prod.fst) = gprod (Vp.map Prod.snd) * gprod RV := DataRepair.gprod_ratioList _ _ _
  have e3 : ginv (Vp.map Prod.fst) = ginv RV * ginv (Vp.map Prod.snd) := by
    have h1 : ginv (Vp.map Prod.fst) * gprod (Vp.map Prod.fst) = 1 := ginv_mul_gprod _
    have h2 : gprod (Vp.map Prod.fst) * (ginv RV * ginv (Vp.map Prod.snd)) = 1 := by
      rw [e2, mul_assoc, ← mul_assoc (gprod RV), gprod_mul_ginv, one_mul, gprod_mul_ginv]
    calc ginv (Vp.map Prod.fst) = ginv (Vp.map Prod.fst) * (gprod (Vp.map Prod.fst) *
          (ginv RV * ginv (Vp.map Prod.snd))) := by rw [h2, mul_one]
      _ = _ := by rw [← mul_assoc, h1, one_mul]
  rw [gprod_map_push, gprod_append, gprod_map_push, gprod_append, gprod_map_push, ← ginv_eq_gprod,
    gprod_map_push, gprod_map_push, e1, e2, e3]
  simp only [mul_assoc, ginv_mul_gprod_mul, gprod_mul_ginv_mul]

end Change

/-- An exponent of a conjugation is at most a common bound. -/
theorem exponent_le {d r N dd NN : ℕ} {K KK : ℝ} (h1 : d + r ≤ dd) (h2 : N ≤ NN) (h3 : 0 ≤ K) (h4 : K ≤ KK) :
    2 * ((((2 * (d + r) + 1) ^ 2 * N : ℕ) : ℝ) * K) ≤ 2 * ((((2 * dd + 1) ^ 2 * NN : ℕ) : ℝ) * KK) := by
  have h5 : (((2 * (d + r) + 1) ^ 2 * N : ℕ) : ℝ) ≤ (((2 * dd + 1) ^ 2 * NN : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) h2
  have h6 : (0 : ℝ) ≤ (((2 * (d + r) + 1) ^ 2 * N : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- **The change list is a weak product.** -/
theorem change_weakProduct {L q : ℕ} [NeZero L] {Tp Vp : List (Gate (Site L) q × Gate (Site L) q)}
    {Kl : List (Gate (Site L) q)} {RT NT RV NV dT dV : ℕ} {KV εT εV : ℝ}
    (hT : CommonAmplitude RT NT 1 (Tp.map Prod.fst)) (hTs : ∀ p ∈ Tp, p.2.supp = p.1.supp)
    (hTd : ∀ p ∈ Tp, DiamLE p.1.supp dT) (hTsz : ∀ p ∈ Tp, (p.1.symm.mul p.2).size ≤ εT)
    (hV : CommonAmplitude RV NV KV (Vp.map Prod.snd)) (hVs : ∀ p ∈ Vp, p.1.supp = p.2.supp)
    (hVd : ∀ p ∈ Vp, DiamLE p.2.supp dV) (hVsz : ∀ p ∈ Vp, (p.2.symm.mul p.1).size ≤ εV)
    (hK : CommonAmplitude 0 1 1 Kl) (hKV : 0 ≤ KV) (hεT : 0 ≤ εT) (hεV : 0 ≤ εV) :
    WeakProduct (dT + dV + 6 * (RT + RV)) (3 * ((2 * (2 * RT + 2 * RV) + 1) ^ 2 * (NT + NV)))
      ((εT + εV) * Real.exp (4 * (2 * ((((2 * (dT + dV + 6 * (RT + RV)) + 1) ^ 2 * (NT + NV + 1) : ℕ) : ℝ) *
        (KV + 1)))))
      ((DataRepair.ratioList Prod.fst Prod.snd Tp ++
        ((DataRepair.ratioList Prod.snd Prod.fst Vp).map (Gate.push Kl) ++
          (DataRepair.ratioList Prod.snd Prod.fst Vp).reverse.map Gate.symm).map
          (Gate.push (Vp.map Prod.snd))).map (Gate.push (Tp.map Prod.fst))) := by
  set dd := dT + dV + 6 * (RT + RV) with hdd
  set NN := NT + NV + 1 with hNN
  set e : ℝ := 2 * ((((2 * dd + 1) ^ 2 * NN : ℕ) : ℝ) * (KV + 1)) with he
  have he0 : 0 ≤ e := by positivity
  have hK1 : (0 : ℝ) ≤ 1 := zero_le_one
  have hKK : (1 : ℝ) ≤ KV + 1 := by linarith
  have hKV1 : KV ≤ KV + 1 := by linarith
  -- the ratios of the thermal gates
  have hRT := localList_ratioList (G := Prod.fst) (G' := Prod.snd) hT zero_le_one hεT hTs hTd hTsz
  have hRT' : LocalList (Tp.map Prod.fst) RT (dT + 2 * RT) 1 (εT * Real.exp e)
      (DataRepair.ratioList Prod.fst Prod.snd Tp) :=
    hRT.mono le_rfl le_rfl le_rfl (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (exponent_le (d := dT) (r := RT) (N := NT) (dd := dd) (NN := NN) (by omega) (by omega) zero_le_one hKK))
      hεT)
  -- the ratios of the amplitude
  have hRV := localList_ratioList (G := Prod.snd) (G' := Prod.fst) hV hKV hεV hVs hVd hVsz
  have hRV' : LocalList (Vp.map Prod.snd) RV (dV + 2 * RV) 1 (εV * Real.exp e)
      (DataRepair.ratioList Prod.snd Prod.fst Vp) :=
    hRV.mono le_rfl le_rfl le_rfl (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (exponent_le (d := dV) (r := RV) (N := NV) (dd := dd) (NN := NN) (by omega) (by omega) hKV hKV1)) hεV)
  have hεVe : 0 ≤ εV * Real.exp e := by positivity
  have hA := hRV'.push hK zero_le_one hεVe
  have hA' : LocalList (Vp.map Prod.snd) RV (dV + 2 * RV) 1 (εV * Real.exp (2 * e))
      ((DataRepair.ratioList Prod.snd Prod.fst Vp).map (Gate.push Kl)) := by
    refine hA.mono (by omega) (by omega) le_rfl ?_
    calc _ ≤ εV * Real.exp e * Real.exp e :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (exponent_le (d := dV + 2 * RV) (r := 0) (N := 1)
            (dd := dd) (NN := NN) (by omega) (by omega) zero_le_one hKK)) hεVe
      _ = εV * Real.exp (2 * e) := by rw [mul_assoc, ← Real.exp_add, two_mul]
  have hB' : LocalList (Vp.map Prod.snd) RV (dV + 2 * RV) 1 (εV * Real.exp (2 * e))
      ((DataRepair.ratioList Prod.snd Prod.fst Vp).reverse.map Gate.symm) :=
    hRV'.symm_reverse.mono le_rfl le_rfl le_rfl (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
      hεV)
  have hAB := hA'.append hB'
  have hL := hAB.push hV hKV (by positivity)
  have hL' : LocalList (Vp.map Prod.snd) (RV + RV) (dV + 2 * RV + 2 * RV) 2 (εV * Real.exp (3 * e))
      (((DataRepair.ratioList Prod.snd Prod.fst Vp).map (Gate.push Kl) ++
        (DataRepair.ratioList Prod.snd Prod.fst Vp).reverse.map Gate.symm).map (Gate.push (Vp.map Prod.snd))) := by
    refine hL.mono le_rfl le_rfl le_rfl ?_
    calc _ ≤ εV * Real.exp (2 * e) * Real.exp e :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (exponent_le (d := dV + 2 * RV) (r := RV) (N := NV)
            (dd := dd) (NN := NN) (by omega) (by omega) hKV hKV1)) (by positivity)
      _ = εV * Real.exp (3 * e) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
  -- both parts with the common anchors
  set A := Tp.map Prod.fst ++ Vp.map Prod.snd with hA
  have hT1 := (hRT'.anchor (List.sublist_append_left _ (Vp.map Prod.snd))).mono
    (r' := RT + 2 * RV) (d' := dT + dV + 4 * (RT + RV)) (a' := (εT + εV) * Real.exp (3 * e))
    (by omega) (by omega) le_rfl (mul_le_mul (by linarith) (Real.exp_le_exp.mpr (by linarith)) (by positivity)
      (by positivity))
  have hL1 := (hL'.anchor (List.sublist_append_right (Tp.map Prod.fst) _)).mono
    (r' := RT + 2 * RV) (d' := dT + dV + 4 * (RT + RV)) (a' := (εT + εV) * Real.exp (3 * e))
    (by omega) (by omega) le_rfl (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hall := hT1.append hL1
  have hfin := hall.push hT zero_le_one (by positivity)
  -- the per-site count of the anchors
  have hAc : ∀ x, A.countP (fun g => x ∈ g.supp) ≤ NT + NV := fun x => by
    rw [hA, List.countP_append]
    exact Nat.add_le_add (hT.count x) (hV.count x)
  have hW := hfin.weakProduct hAc
  refine ⟨fun g hg => (hW.diam g hg).mono (by omega), fun x => (hW.count x).trans ?_,
    fun g hg => (hW.size g hg).trans ?_⟩
  · exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2))
  · calc _ ≤ (εT + εV) * Real.exp (3 * e) * Real.exp e :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (exponent_le (d := dT + dV + 4 * (RT + RV))
            (r := RT) (N := NT) (dd := dd) (NN := NN) (by omega) (by omega) zero_le_one hKK)) (by positivity)
      _ = (εT + εV) * Real.exp (4 * e) := by rw [mul_assoc, ← Real.exp_add]; ring_nf

/-! ### Small facts -/

section Facts
variable {L q : ℕ} [NeZero L]

/-- A map that keeps the supports keeps layers. -/
theorem layered_map {k r : ℕ} {ls : List (List (Gate (Site L) q))} (h : Layered k r ls)
    {f : Gate (Site L) q → Gate (Site L) q} (hf : ∀ g, (f g).supp = g.supp) : Layered k r (ls.map (List.map f)) := by
  refine ⟨by rw [List.length_map]; exact h.1, fun m hm => ?_⟩
  obtain ⟨m₀, hm₀, rfl⟩ := List.mem_map.mp hm
  refine ⟨List.pairwise_map.mpr ((h.2 m₀ hm₀).1.imp fun hd => by rw [hf, hf]; exact hd), fun g hg => ?_⟩
  obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
  rw [hf]; exact (h.2 m₀ hm₀).2 g₀ hg₀

/-- In a layer of disjoint gates at most one gate acts on a site. -/
theorem length_filter_mem_le_one {m : List (Gate (Site L) q)} (h : DisjointLayer m) (x : Site L) :
    (m.filter fun g => x ∈ g.supp).length ≤ 1 := by
  have h1 := length_le_card_of_pairwise_disjoint (S := Gate.supp) (Z := {x})
    (l := m.filter fun g => x ∈ g.supp) (h.sublist List.filter_sublist) fun g hg => by
      have hx : x ∈ g.supp := by simpa using (List.mem_filter.mp hg).2
      exact Finset.not_disjoint_iff.mpr ⟨x, hx, Finset.mem_singleton_self x⟩
  simpa using h1

/-- The weak layers of a resolution with circuits, in the form of `frame_explicit`. -/
theorem weak_layers_spec {k ρ : ℕ} {η : ℝ} {ws : List (List (Gate (Site L) q))} (h : Layered k ρ ws)
    (hs : ∀ g ∈ ws.flatten, g.size ≤ η) : ∀ w ∈ ws, (w.Pairwise fun g h => Commute g.op h.op) ∧
      (∀ g ∈ w, g.size ≤ η ∧ DiamLE g.supp (ρ + 2 * (k * ρ))) ∧
      ∀ x, (w.filter fun g => x ∈ g.supp).length ≤ (2 * (k * ρ) + 1) ^ 2 := fun w hw =>
  ⟨(h.2 w hw).1.imp fun hd => Gate.commute hd,
    fun g hg => ⟨hs g (List.mem_flatten.mpr ⟨w, hw, hg⟩), ((h.2 w hw).2 g hg).mono (by omega)⟩,
    fun x => (length_filter_mem_le_one (h.2 w hw).1 x).trans (Nat.one_le_pow _ _ (by omega))⟩

end Facts

/-! ### The rounded thermal gates -/

section RndData

/-- **Exact data of a rounded gate.** If the rounding condition holds, the rounded gate is `1 + B` with an exact block
of `B`, and `r = 0`. -/
theorem exists_rnd_data (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ C K : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
    {F T : ℕ} {δ a₀ : ℝ} {g : Gate V q}, 1 ≤ F → a₀ < 1 → (∃ B, RndCond F T δ a₀ g B) →
      ExactData F (C * (#g.supp + T + 1) ^ K) a₀ (rnd F T δ a₀ g) := by
  obtain ⟨Cs, Ks, hsum⟩ := exists_sum q hq
  refine ⟨Cs + 2, Ks + 1, fun {V} _ _ {F T δ a₀ g} hF ha h => ?_⟩
  obtain ⟨B, hB, hr⟩ := rnd_of h
  obtain ⟨a, ha0, ha1, -, hBa⟩ := hB.1
  set N := #g.supp + T + 1 with hN
  have hN1 : 1 ≤ N := by omega
  have hY : ExOn g.supp F T a (embed g.supp B) := ⟨B, hBa, rfl⟩
  have hR := hsum (S := g.supp) (ι := Fin 0) (Tf := fun _ => 0) (β := fun _ => a) (B := fun _ => 0)
    (fun _ => 1) (α := a) hF (fun i => i.elim0) ha0 (by simp [ha0.le])
  simp only [Finset.univ_eq_empty, Finset.sum_empty, Fintype.card_fin, add_zero] at hR
  have hcost1 : T + 1 ≤ (Cs + 2) * N ^ (Ks + 1) := by
    have : N ≤ N ^ (Ks + 1) := Nat.le_self_pow (by omega) _
    nlinarith
  have hcost2 : Cs * (#g.supp + 1) ^ Ks + 1 ≤ (Cs + 2) * N ^ (Ks + 1) := by
    have h1 : (#g.supp + 1) ^ Ks ≤ N ^ (Ks + 1) :=
      (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right hN1 (Nat.le_succ _))
    have h2 : 1 ≤ N ^ (Ks + 1) := Nat.one_le_pow _ _ hN1
    nlinarith
  rw [hr]
  refine exactData_of (g := oneAddGate g.supp B hB.norm_lt) ((hY.mono_scale hq hF ha1).mono hcost1)
    ((hR.mono_scale hq hF ha1).mono hcost2) ha ?_
  rw [oneAddGate_op, add_sub_cancel_left, add_zero, inv_one, mul_one]

end RndData

/-! ### The scale of the rounded thermal gates -/

/-- The scale `e^{-2 c₀ r log r}` of a rounded thermal gate at a stage of length `r` is at most an eighth of the size bound
for its length in the weak form. -/
theorem thermal_scale_le {C₀ c₀ : ℝ} (hC₀ : 1 ≤ C₀) (hc₀ : 0 < c₀) {X r s : ℕ} (hX : 2 ≤ X)
    (hY8 : (4 * C₀) ^ 2 ≤ (X : ℝ) ^ (1 / 8 : ℝ)) (hsr : s ≤ r) (hs1 : 1 ≤ s)
    (hsX : Real.exp (-smallc C₀ c₀ * (s * Real.log s)) ≤ (X : ℝ) ^ (-110 : ℝ)) {len : ℕ}
    (hlen : len = if (X : ℝ) ^ (1 / 8 : ℝ) < 4 * C₀ * (r : ℝ) then max r ⌈(X : ℝ) ^ (1 / 8 : ℝ)⌉₊
      else ⌊(X : ℝ) ^ (1 / 8 : ℝ) / 2⌋₊) :
    Real.exp (-(2 * c₀) * (r * Real.log r)) ≤ sizeBound (smallc C₀ c₀) X len / 8 := by
  have hX1 : 1 ≤ X := by omega
  obtain ⟨hY0, hY1, hYX, hY2, hlogX⟩ := rpow_eighth_facts hX1
  set Y : ℝ := (X : ℝ) ^ (1 / 8 : ℝ) with hYdef
  set c := smallc C₀ c₀ with hc
  have hc0 : 0 < c := by rw [hc, smallc]; positivity
  have hcc₀ : c ≤ c₀ := by
    rw [hc, smallc, div_le_iff₀ (by positivity)]
    nlinarith
  have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hs1.trans hsr
  have hs1' : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hX2 : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hlogX0 : 0 < Real.log X := Real.log_pos (by linarith)
  have hlogr : 0 ≤ Real.log r := Real.log_nonneg hr1'
  -- `c s log s ≥ 110 log X`
  have hsl : 110 * Real.log X ≤ c * (s * Real.log s) := by
    have h1 := Real.log_le_log (Real.exp_pos _) hsX
    rw [Real.log_exp, Real.log_rpow (by linarith)] at h1
    linarith
  have hrs : (s : ℝ) * Real.log s ≤ r * Real.log r := rlogr_mono hs1' (by exact_mod_cast hsr)
  have hrl : 110 * Real.log X ≤ c₀ * (r * Real.log r) := by
    have : c * (s * Real.log s) ≤ c₀ * (r * Real.log r) :=
      mul_le_mul hcc₀ hrs (by have := Real.log_nonneg hs1'; positivity) hc₀.le
    linarith
  unfold sizeBound
  by_cases hlong : Y < 4 * C₀ * (r : ℝ)
  · rw [if_pos hlong] at hlen
    have hlen2 : Y ≤ len := by
      rw [hlen]; exact (Nat.le_ceil Y).trans (by exact_mod_cast le_max_right _ _)
    rw [if_neg (not_lt.mpr hlen2)]
    -- `c len log X ≤ c₀ r log r`, as in `gateOK_thermal`
    have hceil : (⌈Y⌉₊ : ℝ) < Y + 1 := Nat.ceil_lt_add_one hY0.le
    have hlen3 : (len : ℝ) ≤ (4 * C₀ + 1) * r := by
      rw [hlen]; push_cast
      refine max_le (by nlinarith [hr1', hC₀]) (by nlinarith [hceil, hlong, hr1', hC₀])
    have hrY : Y ≤ (r : ℝ) ^ 2 := by
      have h1 : Y * Y ≤ (4 * C₀ * r) * (4 * C₀ * r) := mul_self_le_mul_self hY0.le hlong.le
      have h2 : (4 * C₀) ^ 2 * Y ≤ Y * Y := mul_le_mul_of_nonneg_right hY8 hY0.le
      have h3 : (4 * C₀) ^ 2 * Y ≤ (4 * C₀) ^ 2 * r ^ 2 := by linarith only [h1, h2]
      exact le_of_mul_le_mul_left h3 (by positivity)
    have hlogY : Real.log Y ≤ 2 * Real.log r := by
      rw [← Real.log_rpow (by linarith) 2]
      refine Real.log_le_log hY0 ?_
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact hrY
    have hcC : c * (4 * C₀ + 1) * 16 = c₀ := by
      have h4 : (16 * (4 * C₀ + 1)) ≠ 0 := by positivity
      rw [hc, smallc, mul_assoc, mul_comm (4 * C₀ + 1), div_mul_cancel₀ _ h4]
    have hlogY0 : 0 ≤ Real.log Y := Real.log_nonneg hY1
    have h5 : c * len * Real.log X ≤ c₀ * (r * Real.log r) := by
      rw [hlogX]
      have h6 : c * len * (8 * Real.log Y) ≤ c * ((4 * C₀ + 1) * r) * (8 * Real.log Y) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlen3 hc0.le) (by positivity)
      have h7 : c * ((4 * C₀ + 1) * r) * (8 * Real.log Y) ≤ c₀ * (r * Real.log r) := by
        rw [← hcC]
        have h8 : 0 ≤ c * (4 * C₀ + 1) * r := by positivity
        nlinarith only [h8, hlogY]
      linarith
    -- `e^{-2 c₀ r log r} ≤ e^{-c₀ r log r} / 8 ≤ e^{-c len log X} / 8`
    have h9 : Real.exp (-(2 * c₀) * (r * Real.log r)) = Real.exp (-c₀ * (r * Real.log r)) *
        Real.exp (-c₀ * (r * Real.log r)) := by rw [← Real.exp_add]; ring_nf
    have h10 : Real.exp (-c₀ * (r * Real.log r)) ≤ 1 / 8 := by
      rw [show (1 / 8 : ℝ) = Real.exp (-Real.log 8) by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]]
      refine Real.exp_le_exp.mpr ?_
      have h11 : Real.log 8 ≤ 110 * Real.log X := by
        have h8 : (8 : ℝ) ≤ (X : ℝ) ^ 3 := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hX2 3
          norm_num at this ⊢; linarith
        have : Real.log 8 ≤ Real.log ((X : ℝ) ^ 3) := Real.log_le_log (by norm_num) h8
        rw [Real.log_pow] at this
        push_cast at this
        linarith
      linarith
    have h12 : Real.exp (-c₀ * (r * Real.log r)) ≤ Real.exp (-c * len * Real.log X) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [h9]
    calc Real.exp (-c₀ * (r * Real.log r)) * Real.exp (-c₀ * (r * Real.log r))
        ≤ Real.exp (-c * len * Real.log X) * (1 / 8) :=
          mul_le_mul h12 h10 (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp (-c * len * Real.log X) / 8 := by ring
  · rw [if_neg hlong] at hlen
    have hℓs : (len : ℝ) < Y := by
      rw [hlen]
      have : (⌊Y / 2⌋₊ : ℝ) ≤ Y / 2 := Nat.floor_le (by linarith)
      linarith
    rw [if_pos hℓs]
    -- `e^{-2 c₀ r log r} ≤ e^{-2 c s log s} ≤ X^{-220} ≤ X^{-100} / 8`
    have h1 : Real.exp (-(2 * c₀) * (r * Real.log r)) ≤ Real.exp (-c * (s * Real.log s)) ^ 2 := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      have : c * (s * Real.log s) ≤ c₀ * (r * Real.log r) :=
        mul_le_mul hcc₀ hrs (by have := Real.log_nonneg hs1'; positivity) hc₀.le
      push_cast
      linarith
    have h2 : Real.exp (-c * (s * Real.log s)) ^ 2 ≤ ((X : ℝ) ^ (-110 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos _).le hsX 2
    have h3 : ((X : ℝ) ^ (-110 : ℝ)) ^ 2 ≤ (X : ℝ) ^ (-100 : ℝ) / 8 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      rw [show (-110 : ℝ) * ((2 : ℕ) : ℝ) = -100 + (-120) by norm_num, Real.rpow_add (by linarith)]
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Real.rpow_neg (by linarith)]
      refine inv_anti₀ (by norm_num) ?_
      calc (8 : ℝ) ≤ 2 ^ (3 : ℝ) := by norm_num
        _ ≤ (X : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow (by norm_num) hX2 (by norm_num)
        _ ≤ (X : ℝ) ^ (120 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    exact h1.trans (h2.trans h3)

/-! ### The thermal corrections of one step as a common amplitude -/

section Thermal
variable {L q r₀ : ℕ} [NeZero L] {b : ℝ} {C₁ : ℕ} {c₁ : ℝ} {G : Scales L r₀} {H : Interaction L q r₀ b}

theorem flatten_flatMap {α β : Type*} (l : List α) (f : α → List (List β)) :
    (l.flatMap f).flatten = l.flatMap fun a => (f a).flatten := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.flatMap_cons, List.flatten_append, ih]

theorem range_succ_reverse (p : ℕ) : (List.range (p + 1)).reverse = p :: (List.range p).reverse := by
  rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append]

theorem totalDiam_thermal (hF : Facts C₁ c₁ G H) {n : ℕ} :
    ∀ p, n + p ≤ G.p → TotalDiamLE Gate.supp ((List.range p).reverse.flatMap fun i => G.lengthLayers H (n + i))
      (∑ i ∈ range p, 256 * (C₁ * G.len (n + i)))
  | 0, _ => by simpa using TotalDiamLE.nil Gate.supp
  | p + 1, hp => by
    rw [range_succ_reverse, List.flatMap_cons, sum_range_succ]
    exact ((hF.layered (n + p) (by omega)).totalDiamLE.append (totalDiam_thermal hF (n := n) p (by omega))).mono
      (le_of_eq (add_comm _ _))

theorem length_thermal (hF : Facts C₁ c₁ G H) {n : ℕ} :
    ∀ p, n + p ≤ G.p → ((List.range p).reverse.flatMap fun i => G.lengthLayers H (n + i)).length ≤ 256 * p
  | 0, _ => by simp
  | p + 1, hp => by
    rw [range_succ_reverse, List.flatMap_cons, List.length_append]
    have h1 := (hF.layered (n + p) (by omega)).1
    have h2 := length_thermal hF (n := n) p (by omega)
    omega

/-- **The thermal corrections of the stages `n, …, n + p - 1`** form a common amplitude with radius `512 C₁ X`, at most
`256 X` gates at a site and costs at most one. -/
theorem thermal_commonAmplitude (hF : Facts C₁ c₁ G H) (hc₁ : 0 ≤ c₁) {n p X : ℕ} (hnp : n + p ≤ G.p)
    (hX : ∀ j < n + p, G.len j ≤ X) :
    CommonAmplitude (512 * C₁ * X) (256 * X) 1
      ((List.range p).reverse.flatMap fun i => (G.lengthLayers H (n + i)).flatten) := by
  have e := flatten_flatMap (List.range p).reverse fun i => G.lengthLayers H (n + i)
  rw [← e]
  have hpX : p ≤ X := by
    have h1 := le_of_len_le G hX
    omega
  refine CommonAmplitude.of_layers ((totalDiam_thermal hF p hnp).mono ?_) ((length_thermal hF p hnp).trans
    (Nat.mul_le_mul_left _ hpX)) fun g hg => ?_
  · have h1 : ∑ i ∈ range p, G.len (n + i) ≤ ∑ j ∈ range (n + p), G.len j := by
      rw [sum_range_add]
      exact Nat.le_add_left _ _
    have h2 := sum_len_le_of G hX
    calc ∑ i ∈ range p, 256 * (C₁ * G.len (n + i)) = 256 * C₁ * ∑ i ∈ range p, G.len (n + i) := by
          rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
      _ ≤ 256 * C₁ * (2 * X) := Nat.mul_le_mul_left _ (h1.trans h2)
      _ = 512 * C₁ * X := by ring
  · rw [e] at hg
    obtain ⟨i, hi, hg⟩ := List.mem_flatMap.mp hg
    have hi' := List.mem_range.mp (List.mem_reverse.mp hi)
    refine g.costLE_size.mono ((hF.size (n + i) (by omega) g hg).trans ?_)
    rw [Real.exp_le_one_iff]
    have h3 : (1 : ℝ) ≤ G.len (n + i) := by exact_mod_cast G.len_pos (n + i)
    have h4 := Real.log_nonneg h3
    have h5 : 0 ≤ (G.len (n + i) : ℝ) * Real.log (G.len (n + i)) := by positivity
    nlinarith

end Thermal

/-! ### The rounded thermal layers -/

section RoundedLayers

theorem size_oneAddGate_le {V : Type} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] (S : Finset V) (B : Op S q)
    (hB : ‖B‖ ≤ 1 / 2) : (oneAddGate S B (by linarith)).size ≤ 3 * ‖B‖ := by
  have h3 := norm_oneAddGate_inv_le S B hB
  set g := oneAddGate S B (by linarith) with hg
  have h1 : g.op - 1 = embed S B := by rw [hg, oneAddGate_op]; abel
  have h2 : g.inv - 1 = -(g.inv * (g.op - 1)) := by
    rw [Matrix.mul_sub, g.inv_op, Matrix.mul_one]; abel
  rw [Gate.size, h2, norm_neg, h1, norm_embed]
  calc ‖B‖ + ‖g.inv * embed S B‖ ≤ ‖B‖ + ‖g.inv‖ * ‖embed S B‖ := by gcongr; exact norm_mul_le _ _
    _ ≤ ‖B‖ + 2 * ‖B‖ := by rw [norm_embed]; gcongr
    _ = 3 * ‖B‖ := by ring

/-- A rounded gate has size at most three times the scale of the rounding. -/
theorem size_rnd_le {V : Type} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {F T : ℕ} {δ a₀ : ℝ}
    {g : Gate V q} (h : ∃ B, RndCond F T δ a₀ g B) : (rnd F T δ a₀ g).size ≤ 3 * a₀ := by
  obtain ⟨B, hB, hr⟩ := rnd_of h
  obtain ⟨a, -, ha1, ha2, hBa⟩ := hB.1
  rw [hr]
  have h1 := size_oneAddGate_le g.supp B (hBa.norm_le.trans ha2)
  calc _ ≤ 3 * ‖B‖ := h1
    _ ≤ 3 * a₀ := by linarith [hBa.norm_le]

theorem three_le_exp : (3 : ℝ) ≤ Real.exp (3 / 2) := by
  have h1 := Real.exp_one_gt_d9
  have h2 : (1 / 2 : ℝ) + 1 ≤ Real.exp (1 / 2) := Real.add_one_le_exp _
  have e : Real.exp (3 / 2) = Real.exp 1 * Real.exp (1 / 2) := by rw [← Real.exp_add]; norm_num
  rw [e]
  nlinarith

variable {L q r₀ : ℕ} [NeZero L] [NeZero q] {b : ℝ} {C₁ : ℕ} {c₁ : ℝ} {G : Scales L r₀}
  {H : Interaction L q r₀ b}

/-- The scale of the rounding of the thermal gates at the stage `j`. -/
def rndScale (r₀ r : ℕ) : ℝ := Real.exp (-(tailRate r₀ / 2 * (r * Real.log r)))

/-- **The rounded thermal layers** are thermal layers with the rate `tailRate / 4`. -/
theorem thermalLayers_rnd (hF : Facts C₁ c₁ G H) {n p F T₀ : ℕ} {δ₀ : ℝ} (hnp : n + p ≤ G.p)
    (hround : ∀ j < p, ∀ g ∈ (G.lengthLayers H (n + j)).flatten,
      ∃ B, RndCond F T₀ δ₀ (rndScale r₀ (G.len (n + j))) g B)
    (hs : 2 / tailRate r₀ + 1 ≤ Real.log G.s) :
    ThermalLayers (C₁ : ℝ) (tailRate r₀ / 4) G.M (G.len n) p
      (fun i => (G.lengthLayers H (n + i)).map (List.map (rnd F T₀ δ₀ (rndScale r₀ (G.len (n + i)))))) := by
  have hT := hF.thermalLayers hnp
  have htr := tailRate_pos r₀
  refine ⟨fun j hj => layered_map (hT.layered j hj) fun g => rnd_supp _ _ _ _ g, fun j hj g' hg' => ?_,
    fun j hj A d hA => ?_⟩
  · rw [← List.map_flatten] at hg'
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
    refine (size_rnd_le (hround j hj g hg)).trans ?_
    rw [len_add]
    set r := G.len (n + j) with hr
    have hs1 : (1 : ℝ) ≤ Real.log G.s := by
      have : 0 ≤ 2 / tailRate r₀ := by positivity
      linarith
    have hsr : G.s ≤ r := by
      rw [hr, Scales.len]; exact Nat.le_mul_of_pos_left _ (pow_pos G.M_pos _)
    have hs0 : (0 : ℝ) < G.s := by
      have := Real.exp_pos 1
      by_contra h0
      push_neg at h0
      have : Real.log G.s ≤ 0 := Real.log_nonpos (Nat.cast_nonneg _) (h0.trans zero_le_one)
      linarith
    have hr1 : (G.s : ℝ) ≤ r := by exact_mod_cast hsr
    have hlogr : 2 / tailRate r₀ + 1 ≤ Real.log r := hs.trans (Real.log_le_log hs0 hr1)
    have hs3 : (3 : ℝ) ≤ G.s := by
      have h1 : Real.exp 1 ≤ G.s := by
        rw [← Real.exp_log hs0]; exact Real.exp_le_exp.mpr hs1
      have h2 := Real.exp_one_gt_d9
      have h3 : (2 : ℝ) < G.s := by linarith
      have h4 : 2 < G.s := by exact_mod_cast h3
      exact_mod_cast h4
    have hr3 : (3 : ℝ) ≤ r := hs3.trans hr1
    -- `(τ/4) r log r ≥ r / 2 ≥ 3 / 2`
    have hu : 3 / 2 ≤ tailRate r₀ / 4 * (r * Real.log r) := by
      have h1 : (r : ℝ) * (2 / tailRate r₀) ≤ r * Real.log r :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h2 : tailRate r₀ / 4 * ((r : ℝ) * (2 / tailRate r₀)) = r / 2 := by field_simp; ring
      have h3 : tailRate r₀ / 4 * ((r : ℝ) * (2 / tailRate r₀)) ≤ tailRate r₀ / 4 * (r * Real.log r) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith
    have h3e : (3 : ℝ) ≤ Real.exp (tailRate r₀ / 4 * (r * Real.log r)) :=
      three_le_exp.trans (Real.exp_le_exp.mpr hu)
    rw [rndScale]
    have e : Real.exp (-(tailRate r₀ / 2 * (r * Real.log r))) =
        Real.exp (-(tailRate r₀ / 4) * (r * Real.log r)) * Real.exp (-(tailRate r₀ / 4 * (r * Real.log r))) := by
      rw [← Real.exp_add]; ring_nf
    rw [e, Real.exp_neg (tailRate r₀ / 4 * (r * Real.log r))]
    have hpos : 0 < Real.exp (tailRate r₀ / 4 * (r * Real.log r)) := Real.exp_pos _
    have hpos2 : 0 ≤ Real.exp (-(tailRate r₀ / 4) * (r * Real.log r)) := (Real.exp_pos _).le
    rw [← mul_assoc, mul_comm 3, mul_assoc]
    calc Real.exp (-(tailRate r₀ / 4) * (r * Real.log r)) * (3 * (Real.exp (tailRate r₀ / 4 * (r * Real.log r)))⁻¹)
        ≤ Real.exp (-(tailRate r₀ / 4) * (r * Real.log r)) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ hpos2
          rw [← div_eq_mul_inv, div_le_one hpos]; exact h3e
      _ = _ := by rw [mul_one]
  · have h1 := hT.count j hj A d hA
    rw [← List.map_flatten, List.filter_map, List.length_map]
    have e : ((fun g : Gate (Site L) q => decide (¬Disjoint g.supp A)) ∘
        rnd F T₀ δ₀ (rndScale r₀ (G.len (n + j)))) = fun g : Gate (Site L) q => decide (¬Disjoint g.supp A) := by
      funext g; simp only [Function.comp_apply, rnd_supp]
    rw [e]
    exact h1

end RoundedLayers

/-! ### Frames and products -/

section FrameProducts
variable {L q : ℕ} [NeZero L] [NeZero q]

/-- **Exact data through the frame**, with the cost bounded by the number of spins of the gate. -/
theorem frame_data (hq : 2 ≤ q) {k ρ F D T T' Nc : ℕ} {a a' : ℝ} {us : List (List (Gate (Site L) q))}
    {g : Gate (Site L) q} (hF : 1 ≤ F) (hus : FrameGates k ρ F D us) (hg : ExactData F T a g) (ha : a < 1)
    (ha' : a ≤ a') (hc : #g.supp ≤ Nc) (hT : T + 2 * (k * (Nc * (2 * (k * ρ) + 1) ^ 2) * D) + 1 ≤ T') :
    ExactData F T' a' (Gate.conj us.flatten g) := by
  have h1 := ExactData.conj hg hus.2 ha
  have h2 := hus.1.length_hit_le g.supp
  refine ExactData.mono hq hF h1 ?_ ha'
  calc T + 2 * ((hit us.flatten g.supp).length * D) + 1 ≤
        T + 2 * (k * (Nc * (2 * (k * ρ) + 1) ^ 2) * D) + 1 := by
        gcongr; exact h2.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc))
    _ ≤ T' := hT

theorem prod_map_gprod_flatten (D : ℕ → List (List (Gate (Site L) q))) :
    ∀ l : List ℕ, (l.map fun j => gprod (D j).flatten).prod = gprod (l.flatMap fun j => (D j).flatten)
  | [] => by simp
  | j :: l => by
    rw [List.map_cons, List.prod_cons, List.flatMap_cons, gprod_append, prod_map_gprod_flatten D l]

theorem thermalProd_eq_gprod (p : ℕ) (D : ℕ → List (List (Gate (Site L) q))) :
    thermalProd p D = gprod ((List.range p).reverse.flatMap fun j => (D j).flatten) :=
  prod_map_gprod_flatten D _

end FrameProducts

end ExactRoom

end GibbsDepth
