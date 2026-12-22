import GibbsDepth.FirstPass
import GibbsDepth.CorridorLinked
import GibbsDepth.CorridorOrder

/-!
# The second pass: all corridors of the mesh

This file builds the second pass of the assembly, `CorridorPass`, over the first pass of `FirstPass.lean`, for
every set `exc` of exceptional junctions and every choice of the replacements at the other junctions. It
combines
* the exact cuts and the linked operations at all corridors (`CorridorLinked.lean`),
* the relative order at a corridor (`CorridorOrder.lean`), which gives the reference `S e` as a positive
  combination of products of operators on the two sides,
* the transport of changes (`MeshTransport.lean`).

**Main result**
* `exists_secondPass`: the second pass exists with the accuracy `m^(-a)` for any exponent `a`, if the fields
  of the replacements have norms at most `r^p` and `log s ≥ C₀ (1 + b)`. Changes are moved to the output at
  the cost `m^(p + 6)`, and there are `MeshTransport.edgeColors` colors.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace GibbsDepth
open OrientedBase Schedule Assembly MeshData DiskData SeamScales MeshTransport

/-- **The second pass exists**, over every first pass with the properties `IsFirstPass`. -/
theorem exists_secondPass (ρ₀ q : ℕ) [NeZero q] (hq : 2 ≤ q) (K : LengthConsts) (Cs a p : ℕ) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ {L : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q ρ₀ b) {G : Scales L ρ₀}
      {A : MeshData G} (t : SeamScales A) (hG : K.Good (1 + b) G.s ρ₀) (hM : G.M = 10000)
      (hL : 100 * K.ringRadius (1 + b) G.s ≤ L), t.Tight Cs → C₀ * (1 + b) ≤ Real.log G.s →
        A.toDiskLengths = K.diskLengths (1 + b) G hG hM hL → A.m ≤ 10 ^ 8 * K.ringRadius (1 + b) G.s →
          ∀ {δ₁ Λ₁ : ℝ} {c₁ ρ : ℕ}
            (D : DiskPass q A.sq δ₁ Λ₁ c₁ (Real.exp (-(G.s : ℝ) ^ (1 / 8 : ℝ))) ρ)
            (cfg : ∀ v, D.Ξ v → Cfg (A.dsk v) q), IsFirstPass t H ((A.r : ℝ) ^ p) D cfg → 10 * A.m ≤ ρ →
              ∀ (exc : Finset (Vtx A.n)) (ξ : ∀ v, D.Ξ v),
                Nonempty (CorridorPass D (1 / (A.m : ℝ) ^ a) ((A.m : ℝ) ^ (p + 6)) edgeColors exc ξ) := by
  obtain ⟨κ, hκ, h₁⟩ := exists_corridor_linked ρ₀ 10000 Cs
  obtain ⟨C₁, hC₁, h₁⟩ := h₁ p
  obtain ⟨C₂, hC₂, h₂⟩ := exists_corridor_fresh ρ₀ 10000 Cs q hq hκ
  obtain ⟨C₃, hC₃, h₃⟩ := exists_order_corridor_band ρ₀ q Cs (a + 1) p
  obtain ⟨C₄, hC₄, h₄⟩ := exists_corridor_transport_pow ρ₀ 10000
  obtain ⟨C₅, hC₅, h₅⟩ := K.exists_corridorScale
  obtain ⟨C₆, hC₆, h₆⟩ := exists_orderScales K 1
  have ha₀ : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  refine ⟨C₁ + C₂ + C₃ + C₄ + C₅ + C₆ + (20 * (a + 1 : ℕ) + 1000), by push_cast; linarith, ?_⟩
  intro L _ b H G A t hG hM hL ht hs hA hm δ₁ Λ₁ c₁ ρ D cfg hD hρ exc ξ
  have hb := WeightedEvolution.strength_nonneg H
  have hy : 1 ≤ 1 + b := by linarith
  push_cast at hs
  have use : ∀ {C : ℝ}, C ≤ C₁ + C₂ + C₃ + C₄ + C₅ + C₆ + (20 * (a + 1) + 1000) →
      C * (1 + b) ≤ Real.log G.s := fun h =>
    (mul_le_mul_of_nonneg_right h (by linarith)).trans hs
  have hs₀ : (0 : ℝ) < G.s := Nat.cast_pos.mpr G.s_pos
  have hs₁ : (1 : ℝ) ≤ G.s := by exact_mod_cast G.s_pos
  have hsize := A.sizes
  have hrm : (A.r : ℝ) ≤ A.m := by exact_mod_cast (by omega : A.r ≤ A.m)
  have hm₁ : (1000 : ℝ) ≤ A.m := by exact_mod_cast hsize.2.2.2.2
  have hscale : A.CorridorScale := h₅ hG hM hL (use (by linarith)) A hA hm
  have hord : t.OrderScales 1 b Cs := h₆ hG hM hL (use (by linarith)) hA hm ht
  -- the configurations
  let ξ' : ∀ v, Cfg (A.dsk v) q := fun v => cfg v (ξ v)
  have hcap : ∀ v ∉ exc, ∀ i, ‖(ξ' v).P i‖ ≤ (A.r : ℝ) ^ p := fun v _ i => hD.norm_le v (ξ v) i
  have hcap' : ∀ v ∉ exc, ∀ i, ‖(ξ' v).P i‖ ≤ (A.m : ℝ) ^ p := fun v hv i =>
    (hcap v hv i).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hrm p)
  -- Proposition 10
  obtain ⟨T, Dg, κ', hT, hTc⟩ := h₁ H t hM (use (by linarith)) ht hscale hcap
  have hη : Real.exp (-((G.s : ℝ) ^ (1 / 5 : ℝ))) ≤ ((A.m : ℝ) ^ (a + 1))⁻¹ :=
    exp_root_le_pow hscale (by
      have h7 : (20 * ((a : ℝ) + 1)) * (1 + b) ≤ Real.log G.s := use (by linarith)
      push_cast
      nlinarith)
  -- the relative order
  have horder : ∀ e : Tested exc, ∃ (k : ℕ) (c : Fin k → ℝ) (P₁ P₂ : Fin k → Op (Site L) q), (∀ j, 0 ≤ c j) ∧
      (∀ j, (P₁ j).PosSemidef ∧ SupportedOn {x ∈ A.band e.1 \ A.corr e.1 | A.sq x = side1 e.1} (P₁ j)) ∧
      (∀ j, (P₂ j).PosSemidef ∧ SupportedOn {x ∈ A.band e.1 \ A.corr e.1 | A.sq x = side2 e.1} (P₂ j)) ∧
      RelOrder (1 / (A.m : ℝ) ^ (a + 1)) (∑ j, (c j : ℂ) • (P₁ j * P₂ j))
        (cutWeight (A.corr e.1) (t.corridorCut H exc ξ' e).G (t.cRin H exc ξ' e.1)) := fun e =>
    h₃ H t ht.h₀_le ht.le_kw hM (use (by linarith)) hscale.log_mesh_le hord.width ξ' hcap' e.2.1 e.2.2
      (t.corridorCut_G H exc ξ' e)
  choose k c P₁ P₂ hc hP₁ hP₂ hrel using horder
  let S : Tested exc → Op (Site L) q := fun e => ∑ j, (c e j : ℂ) • (P₁ e j * P₂ e j)
  have hinv : (0 : ℝ) < ((A.m : ℝ) ^ (a + 1))⁻¹ := by positivity
  have hinv₁ : ((A.m : ℝ) ^ (a + 1))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hsum : 1 / (A.m : ℝ) ^ (a + 1) + 2 * Real.exp (-((G.s : ℝ) ^ (1 / 5 : ℝ))) ≤ 1 / (A.m : ℝ) ^ a := by
    have e1 : 1 / (A.m : ℝ) ^ a = A.m * ((A.m : ℝ) ^ (a + 1))⁻¹ := by
      rw [pow_succ]; field_simp
    rw [e1, one_div]
    nlinarith
  have hS : ∀ e, ((1 - 1 / (A.m : ℝ) ^ a : ℝ) : ℂ) • S e ≤ (κ' e).op * (κ' e).opᴴ ∧
      (κ' e).op * (κ' e).opᴴ ≤ ((1 + 1 / (A.m : ℝ) ^ a : ℝ) : ℂ) • S e := fun e => by
    have h7 := (hT e).order_ge
    have h8 := (hT e).order_le
    rw [t.corridorCut_Q H exc ξ' e (t.corridorCut_G H exc ξ' e)] at h7 h8
    have hS' := (hrel e).posDef.posSemidef
    obtain ⟨h9, h10⟩ := (hrel e).comp (by positivity) (by rw [one_div]; exact hinv₁) (Real.exp_nonneg _)
      (hη.trans hinv₁) h7 h8
    exact ⟨(OrderOnSpins.smul_mono_left hS' (by linarith)).trans h9,
      h10.trans (OrderOnSpins.smul_mono_left hS' (by linarith))⟩
  -- the comparison of the errors
  have hroot₁ : (1 : ℝ) ≤ (G.s : ℝ) ^ (1 / 8 : ℝ) := Real.one_le_rpow hs₁ (by norm_num)
  have hroot : (G.s : ℝ) ^ (1 / 8 : ℝ) + 1 ≤ (G.s : ℝ) ^ (1 / 5 : ℝ) := by
    have h7 : (G.s : ℝ) ^ (1 / 5 : ℝ) = (G.s : ℝ) ^ (1 / 8 : ℝ) * (G.s : ℝ) ^ (3 / 40 : ℝ) := by
      rw [← Real.rpow_add hs₀]; norm_num
    have h8 : (2 : ℝ) ≤ (G.s : ℝ) ^ (3 / 40 : ℝ) := by
      rw [Real.rpow_def_of_pos hs₀]
      have h9 : (1000 : ℝ) * (1 + b) ≤ Real.log G.s := use (by linarith)
      have h10 := Real.add_one_le_exp (Real.log G.s * (3 / 40))
      linarith
    rw [h7]
    nlinarith
  -- the pass
  obtain ⟨d₁, d₂, d₃, d₄, d₅⟩ := t.corridor_cones exc
  have hexp : max 2 (max p (p + 4)) + 2 = p + 6 := by omega
  have htr := h₄ t hM (use (by linarith)) hcap'
    (fun e : Tested exc => (t.corridor_ratios H ξ' e.2.1 e.2.2).1.mono (t.lineZone_subset_band ξ' e.1))
    (fun e => (t.corridor_ratios H ξ' e.2.1 e.2.2).2.1) (T := T) (fun e => (hT e).supp_T.subset) hTc
    (cRO_mul_cRin t H exc ξ')
  rw [hexp] at htr
  let P : CutPass (Site L) q (Tested exc) (1 / (A.m : ℝ) ^ a) ((A.m : ℝ) ^ (p + 6)) edgeColors :=
    { A := t.mamp exc ξ' H
      N := fun e => A.corr e.1
      zone := fun e => A.band e.1
      cone := fun e => A.corrCone exc e.1
      u := fun e => t.cu H exc ξ' e.1
      g := fun e => t.cg H exc ξ' e.1
      T := fun e => (T e).op
      K := fun e => (κ' e).op
      S := S
      RO := t.cRO H exc ξ'
      Rin := fun e => t.cRin H exc ξ' e.1
      color := fun e => edgeColor e.1
      disjoint := fun i j h => (disjoint_corr fun h' => h (Subtype.ext h')).mono
        (union_comm _ _).le (union_comm _ _).le
      zone_subset := d₁
      cone_disjoint := d₂
      supp_u := fun e => (t.corridor_ratios H ξ' e.2.1 e.2.2).1.mono (t.lineZone_subset_band ξ' e.1)
      unitary_u := fun e => (t.corridor_ratios H ξ' e.2.1 e.2.2).2.1
      supp_g := fun e => (t.corridor_ratios H ξ' e.2.1 e.2.2).2.2.1.mono (t.lineZone_subset_band ξ' e.1)
      isUnit_g := fun e => (t.corridor_ratios H ξ' e.2.1 e.2.2).2.2.2
      supp_T := fun e => (hT e).supportedOn_T
      isUnit_T := fun e => LinkedCutAux.isUnit_op (T e)
      supp_K := fun e => (hT e).supportedOn_κ
      supp_S := fun e => SupportedOn.sum fun j _ => (((hP₁ e j).2.mono (filter_subset _ _)).mul
        ((hP₂ e j).2.mono (filter_subset _ _))).smul _
      supp_RO := fun e => (t.corridor_cut H exc ξ').2.1.mono (compl_subset_compl.mpr
        ((subset_biUnion_of_mem (fun e : Tested exc => A.corr e.1) (mem_univ e)).trans subset_union_left))
      isUnit_RO := isUnit_part t H exc ξ' _
      supp_Rin := (t.corridor_cut H exc ξ').2.2
      isUnit_Rin := fun e => isUnit_part t H exc ξ' _
      cut := (t.corridor_cut H exc ξ').1
      linked := fun e => by
        have h7 := (hT e).linked
        rwa [t.corridorCut_R H exc ξ' e, t.corridorCut_G H exc ξ' e] at h7
      order_le := fun e => (hS e).1
      le_order := fun e => (hS e).2
      transport := htr }
  have hfresh : ∀ e, P.Fresh e ∅ ∅ (Real.exp (-(G.s : ℝ) ^ (1 / 8 : ℝ))) := fun e => by
    refine (h₂ H t hM (use (by linarith)) ht hscale (hT e) (P := P) rfl rfl rfl
      (congrFun (t.corridorCuts_Rin H exc ξ') e).symm).mono ?_ ?_
    · have e1 : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log two_pos).symm
      have h7 := Real.log_two_lt_d9
      rw [e1, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    · rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have := Real.add_one_le_exp ((G.s : ℝ) ^ (1 / 8 : ℝ))
      linarith
  have hunused : D.unused exc = excᶜ.biUnion A.unused := by
    rw [DiskPass.unused, hD.inside, hD.used]; rfl
  exact ⟨{ P with
    A_eq := by
      change t.mamp exc ξ' H = _
      rw [DiskPass.opened, hD.left, hD.right, hD.outside, hD.inner, cprod_congr fun v _ => hD.repl v (ξ v),
        opened_eq]
    separable := fun e => ⟨k e, c e, P₁ e, P₂ e, hc e, hP₁ e, hP₂ e, rfl⟩
    fresh := hfresh
    avoid_unused := fun e => by rw [hunused]; exact d₃ e
    avoid_exc := fun e v hv => by
      rw [hD.zone]
      exact (d₄ e v hv).mono_right ((A.bandW_subset_vtxBall v).trans (vtxBall_mono (by
        have := A.toDiskLengths.scales; omega)))
    components := fun good lab h₁ h₂ => by rw [hunused]; exact t.components H exc ξ' good lab h₁ h₂
    squares := fun e x hx => sq_of_mem_corr ((union_comm _ _).le hx)
    diam_cone := fun e => (d₅ e).mono (by omega) }⟩

end GibbsDepth
