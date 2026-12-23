import GibbsDepth.DiskLinked
import GibbsDepth.MeshTransport
import GibbsDepth.OpenedRegular
import GibbsDepth.CorridorOrder

/-!
# The first pass: all disks of the mesh

This file builds the first pass of the assembly, `DiskPass`, for the oriented amplitude `G.tiltAmp H` on a
mesh. It combines
* the exact cuts and the linked operations at all disks (`DiskLinked.lean`),
* a comparison of pressures at the disks, `RingComparison`, which is a hypothesis; for one ring it is proved
  in `RingPressure.lean`,
* the regularity of the amplitudes of the opened disks (`OpenedRegular.lean`),
* the relative order at a disk (`DiskOrder.lean`), which gives the reference `S v` as a positive combination
  of the outside weights of finitely many opened disks,
* the transport of changes (`MeshTransport.lean`).

**Main results**
* `IsFirstPass t H cap D cfg`: the facts about the pass `D` that the second pass uses. Its parts are those of
  the mesh amplitude, and the replacement `ξ` at `v` is the opened disk with the configuration `cfg v ξ`.
* `RingComparison`: the comparison of pressures at all disks of a mesh, which is the input of this file.
* `exists_firstPass`: the first pass exists, with any fixed accuracy `δ`, for `log s ≥ C₀ (1 + b)`.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace GibbsDepth
open OrientedBase Schedule Assembly MeshData DiskData

/-- **The first pass at the mesh `A`.** The parts of the pass `D` are those of the mesh amplitude: the insides
are the disks, and the replacement `ξ` at `v` is the opened disk with the configuration `cfg v ξ`, whose
fields have norm at most `cap`. The second pass uses only these facts. -/
structure IsFirstPass {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} (t : SeamScales A) {b : ℝ}
    (H : Interaction L q ρ₀ b) (cap : ℝ) {δ Λ η : ℝ} {c ρ : ℕ} (D : DiskPass q A.sq δ Λ c η ρ)
    (cfg : ∀ v, D.Ξ v → Cfg (A.dsk v) q) : Prop where
  amp : D.A = G.tiltAmp H
  inside : D.N = fun v => (A.dsk v).disk
  zone : D.zone = A.bandW
  used : D.used = fun v => (A.dsk v).used
  left : D.u = A.du H
  right : D.g = A.dg H
  outside : D.RO = A.dRO H
  inner : D.Rin = A.dRin H
  repl : ∀ v ξ, D.M v ξ = t.M H v (cfg v ξ)
  norm_le : ∀ v ξ i, ‖(cfg v ξ).P i‖ ≤ cap

/-- **The comparison of pressures at all disks of a mesh**, with the loss `c₀`, for the replacements with
fields of norm at most `r^p` and for operators near the boundary of the disk with norms at most `r²`. For one
ring it follows from `exists_mesh_comparison`. -/
def RingComparison {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] (A : MeshData G) {b : ℝ}
    (H : Interaction L q ρ₀ b) (p : ℕ) (c₀ : ℝ) : Prop :=
  ∀ v : Vtx A.n, PressureComparison ((A.dsk v).disk \ (A.dsk v).deep) ((A.dsk v).diskHam H)
    (fun ξ : (A.dsk v).Repl q ((A.r : ℝ) ^ p) => (A.dsk v).openedHam H ξ.1.1 ξ.1.2) ((A.r : ℝ) ^ 2) c₀

namespace MeshData
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] [NeZero q] {A : MeshData G}
  (hD : 32 * (769 * G.M ^ 2 * G.s) ≤ A.D) {b : ℝ} (H : Interaction L q ρ₀ b) (v : Vtx A.n)

/-- The terms in `A.dcut v` cross the boundary of the disk. -/
theorem isBoundaryCut_dcut (A : MeshData G) (v : Vtx A.n) : (A.dsk v).IsBoundaryCut (A.dcut v) :=
  fun _ hZ => mem_dcut.mp hZ

/-- The outside weight of Proposition 10 is `cutWeight`. -/
theorem diskCut_Q : (A.diskCut hD H v).Q =
    cutWeight (A.dsk v).disk (G.cutGate H (A.dcut v)) (A.dRin H v) := by
  have hL := MeshAmplitude.stepRule_isUnitary G q
  have hR : (G.stepRule (q := q) rapid_A).amp G.tiltRule ((A.diskCuts hD H).cut v).inner = A.dRin H v :=
    congrFun (diskCuts_Rin hD H) v
  have h1 : (A.diskCut hD H v).Q = (((A.diskCuts hD H).cut v).linkedCut hL).Q :=
    CutFamily.linkedCut_Q (A.diskCuts hD H) hL v
  have h2 := AmpCut.linkedCut_Q ((A.diskCuts hD H).cut v) hL
  have h3 : Transport.ptrace (A.dsk v).disk (((G.stepRule (q := q) rapid_A).amp G.tiltRule
      ((A.diskCuts hD H).cut v).inner)ᴴ * (G.stepRule (q := q) rapid_A).amp G.tiltRule
        ((A.diskCuts hD H).cut v).inner) = _ := (((A.diskCuts hD H).cut v).linkedCut hL).trace_M
  have h4 : SupportedOn (A.dsk v).disk ((G.stepRule (q := q) rapid_A).amp G.tiltRule
      ((A.diskCuts hD H).cut v).inner) := (((A.diskCuts hD H).cut v).linkedCut hL).supp_M
  rw [hR] at h2 h3 h4
  rw [h1, h2, cutWeight_eq h3 h4, Scales.cutGate_op, diskCuts_N]

/-- All bounded configurations of the disk `v`, as replacements in the sense of `DiskOrder.lean`. -/
def ofRepl (A : MeshData G) (v : Vtx A.n) {cap : ℝ} (ξ : (A.dsk v).Repl q cap) : Cfg (A.dsk v) q where
  σ := ξ.1.1
  P := ξ.1.2
  herm i := (ξ.2 i).1
  supp i := (ξ.2 i).2.1

end MeshData

namespace FirstPass

/-- The scalar conditions of the first pass follow from the size of `s`. -/
theorem numbers {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 ≤ κ) (p : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {y s r m D : ℝ}, 1 ≤ y → C * y ≤ Real.log s → 0 < s → s ≤ r → r ≤ m → s ^ 6 ≤ D →
      Real.log m ≤ s ^ (1 / 8 : ℝ) → r ^ p ≤ Real.exp D ∧ Real.exp (-s) ≤ δ ∧ Real.exp (-(s / 2)) ≤ δ ∧
        2 * (κ * y) ≤ s ∧ Real.exp (-(s / 4)) ≤ Real.exp (-s ^ (1 / 8 : ℝ)) := by
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hδ' : 0 ≤ 2 / δ := by positivity
  refine ⟨8 * p + 2 * κ + 2 / δ + 100, by linarith, ?_⟩
  intro y s r m D hy hC hs hsr hrm hD hm
  set x := Real.log s with hx
  have hy0 : 0 ≤ y := by linarith
  have h1 : 8 * p + 2 * κ + 2 / δ + 100 ≤ x := (le_mul_of_one_le_right (by linarith) hy).trans hC
  have hex : Real.exp x = s := Real.exp_log hs
  have h8 : s ^ (1 / 8 : ℝ) = Real.exp (x / 8) := by
    rw [Real.rpow_def_of_pos hs]; congr 1; ring
  have hr0 : 0 < r := by linarith
  have hxs : x ≤ s := by have := Real.add_one_le_exp x; rw [hex] at this; linarith
  have h2s : 2 / s ≤ δ := by
    rw [div_le_iff₀ hs]
    have h2 : 2 / δ ≤ s := by linarith
    rwa [div_le_iff₀' hδ] at h2
  have hexp : ∀ {z : ℝ}, 0 < z → Real.exp (-z) ≤ 1 / z := fun {z} hz => by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ hz (by have := Real.add_one_le_exp z; linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h2 : r ^ p = Real.exp (p * Real.log r) := by
      rw [Real.exp_nat_mul, Real.exp_log hr0]
    rw [h2]
    refine Real.exp_le_exp.mpr (le_trans ?_ hD)
    have h3 : (p : ℝ) ≤ Real.exp (x / 8) := by have := Real.add_one_le_exp (x / 8); linarith
    have h4 : Real.log r ≤ Real.exp (x / 8) := by
      rw [← h8]; exact (Real.log_le_log hr0 hrm).trans hm
    calc (p : ℝ) * Real.log r ≤ Real.exp (x / 8) * Real.exp (x / 8) := by
          have := Real.exp_nonneg (x / 8)
          exact (mul_le_mul_of_nonneg_left h4 hp).trans (mul_le_mul_of_nonneg_right h3 this)
      _ = Real.exp (x / 4) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ s := by rw [← hex]; exact Real.exp_le_exp.mpr (by linarith)
      _ ≤ s ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
  · refine (hexp hs).trans (le_trans ?_ h2s)
    gcongr
    norm_num
  · refine (hexp (by positivity : 0 < s / 2)).trans (le_trans (le_of_eq ?_) h2s)
    rw [one_div_div]
  · have h2 : 2 * κ * y ≤ (8 * p + 2 * κ + 2 / δ + 100) * y :=
      mul_le_mul_of_nonneg_right (by linarith) hy0
    linarith
  · refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    rw [h8]
    have h2 : Real.exp (x / 8) * 4 ≤ s := by
      have h3 : (4 : ℝ) ≤ Real.exp (7 * x / 8) := by
        have := Real.add_one_le_exp (7 * x / 8); linarith
      calc Real.exp (x / 8) * 4 ≤ Real.exp (x / 8) * Real.exp (7 * x / 8) := by gcongr
        _ = s := by rw [← Real.exp_add, ← hex]; congr 1; ring
    linarith

end FirstPass

/-- **The first pass exists.** For a mesh with the comparison of pressures at all disks, for lengths with the
properties `DiskScale` and `OrderScales`, and for cells with `log s ≥ C₀ (1 + b)`, the oriented amplitude has
a first pass at the disks. The accuracy `δ` is any constant, changes are moved to the output at the cost `m³`,
and there is one color. The fields of the replacements have norm at most `r^p`. -/
theorem exists_firstPass (ρ₀ q : ℕ) [NeZero q] (hq : 2 ≤ q) (Cs p : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ {L : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q ρ₀ b) {G : Scales L ρ₀}
      {A : MeshData G} (t : SeamScales A), G.M = 10000 → C₀ * (1 + b) ≤ Real.log G.s → A.DiskScale →
        t.OrderScales 1 b Cs → RingComparison A H p (δ / (8 * 10 ^ 4)) → ∀ ρ : ℕ, 10 * A.m ≤ ρ →
          ∃ (D : DiskPass q A.sq δ ((A.m : ℝ) ^ 3) 1 (Real.exp (-(G.s : ℝ) ^ (1 / 8 : ℝ))) ρ)
            (cfg : ∀ v, D.Ξ v → Cfg (A.dsk v) q), IsFirstPass t H ((A.r : ℝ) ^ p) D cfg := by
  obtain ⟨C₁, κ, hC₁, hκ, h₁⟩ := exists_disk_linked ρ₀ 10000
  obtain ⟨C₂, hC₂, h₂⟩ := exists_disk_fresh ρ₀ 10000 q hq hκ
  obtain ⟨κ₃, hκ₃, h₃⟩ := exists_order_disk ρ₀ 10000
  obtain ⟨C₃, hC₃, h₃⟩ := h₃ (δ := δ / 2) (by positivity) (by linarith)
  obtain ⟨C₄, hC₄, h₄⟩ := exists_disk_transport_pow ρ₀ 10000 (zero_le_one.trans hκ)
  obtain ⟨C₆, hC₆, h₆⟩ := exists_openedRegular ρ₀ q Cs p
  obtain ⟨C₉, hC₉, h₉⟩ := FirstPass.numbers (δ := δ / (8 * 10 ^ 4)) (by positivity) hκ₃ p
  refine ⟨C₁ + C₂ + C₃ + C₄ + C₆ + C₉ + 100, by linarith, ?_⟩
  intro L _ b H G A t hM hs hD ht hcomp ρ hρ
  have ht₁ := ht.tight.h₀_le
  have ht₂ := ht.tight.le_kw
  have hb := WeightedEvolution.strength_nonneg H
  have use : ∀ {C : ℝ}, C ≤ C₁ + C₂ + C₃ + C₄ + C₆ + C₉ + 100 → C * (1 + b) ≤ Real.log G.s := fun h =>
    (mul_le_mul_of_nonneg_right h (by linarith)).trans hs
  have hs₀ : (0 : ℝ) < G.s := Nat.cast_pos.mpr G.s_pos
  have hD₀ := hD.reach_le
  have hzw : G.zw ≤ A.D := zw_le_of_margin hD₀
  have h₀ := A.toDiskLengths.scales
  have h₀' := A.sizes
  have hsr : (G.s : ℝ) ≤ A.r := by
    have h1 := hD.radius_ge
    have h2 : G.s * 1 ≤ G.s * A.D := Nat.mul_le_mul_left _ (by have := A.band_lengths; omega)
    exact_mod_cast (by omega : G.s ≤ A.r)
  have n₁ := ht.pitch
  obtain ⟨n₂, n₃, n₄, n₆, n₇⟩ := h₉ (y := 1 + b) (s := G.s) (r := A.r) (m := A.m) (D := A.D)
    (by linarith) (use (by linarith)) hs₀ hsr (by exact_mod_cast (by omega : A.r ≤ A.m))
    (by exact_mod_cast hD.margin_ge) n₁
  have hr1 : (1 : ℝ) ≤ A.r := by exact_mod_cast (by omega : 1 ≤ A.r)
  have hs1 : (1 : ℝ) ≤ G.s := by exact_mod_cast G.s_pos
  have hrm : (A.r : ℝ) ≤ A.m := by exact_mod_cast (by omega : A.r ≤ A.m)
  -- the distance of the ring from the boundary
  have hsD : 10 ^ 6 * 10000 ^ 2 * G.s ≤ A.D := by
    have h1 := G.hs
    have h2 : 1000 ≤ G.s := by omega
    calc 10 ^ 6 * 10000 ^ 2 * G.s ≤ 1000 ^ 5 * G.s := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ G.s ^ 5 * G.s := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h2 5)
      _ = G.s ^ 6 := (pow_succ _ _).symm
      _ ≤ A.D := hD.margin_ge
  -- Proposition 10
  obtain ⟨T, D, κ', hT, hTc⟩ := h₁ H A hD hM (use (by linarith))
  -- the relative order
  have hlogr : Real.log A.r ≤ (G.s : ℝ) ^ (1 / 8 : ℝ) :=
    (Real.log_le_log (by linarith) hrm).trans n₁
  have horder : ∀ v : Vtx A.n, ∃ (n : ℕ) (a : Fin n → ℝ)
      (ξ : Fin n → (A.dsk v).Repl q ((A.r : ℝ) ^ (p))), (∀ j, 0 ≤ a j) ∧
        RelOrder (δ / 2) (∑ j, (a j : ℂ) • Transport.ptrace (A.dsk v).used
          ((t.M H v (ofRepl A v (ξ j)))ᴴ * t.M H v (ofRepl A v (ξ j)) *
            ((G.cutGate H (A.dcut v)).op * (G.cutGate H (A.dcut v)).opᴴ)))
          (cutWeight (A.dsk v).disk (G.cutGate H (A.dcut v)) ((A.dsk v).diskAmp H)) := fun v => by
    have hcomp' : PressureComparison ((A.dsk v).disk \ (A.dsk v).deep) ((A.dsk v).diskHam H)
        (fun ξ : (A.dsk v).Repl q ((A.r : ℝ) ^ p) => (A.dsk v).openedHam H ξ.1.1 ξ.1.2)
        (2 * (κ₃ * (1 + b) * A.r)) (δ / (8 * 10 ^ 4)) := by
      refine (hcomp v).mono Subset.rfl ?_ le_rfl
      calc 2 * (κ₃ * (1 + b) * A.r) = 2 * (κ₃ * (1 + b)) * A.r := by ring
        _ ≤ A.r * A.r := mul_le_mul_of_nonneg_right (n₆.trans hsr) (by linarith)
        _ = (A.r : ℝ) ^ 2 := (pow_two _).symm
    exact h₃ H (A.dsk v) hM (use (by linarith)) hsD
      hlogr (isBoundaryCut_dcut A v) (cap := (A.r : ℝ) ^ (p)) n₂
      (ε := Real.exp (-(G.s : ℝ))) (n₃.trans (by linarith)) (c₀ := δ / (8 * 10 ^ 4)) (by linarith)
      (Mo := fun ξ => t.M H v (ofRepl A v ξ))
      (fun ξ => h₆ H t ht₁ ht₂ hM (use (by linarith)) n₁ v (ofRepl A v ξ) fun i =>
        (ξ.2 i).2.2.trans (pow_le_pow_left₀ (by linarith) hrm _))
      (fun ξ => t.supportedOn_M H v _) hcomp'
  choose n a ξ ha₀ hord using horder
  -- the pass
  set F := A.diskCuts hD₀ H with hF
  have hstep := MeshAmplitude.stepRule_isUnitary G q
  set S : Vtx A.n → Op (Site L) q := fun v => ∑ j, (a v j : ℂ) • Transport.ptrace (A.dsk v).used
    ((t.M H v (ofRepl A v (ξ v j)))ᴴ * t.M H v (ofRepl A v (ξ v j)) * (A.dg H v * (A.dg H v)ᴴ)) with hS
  have hg : ∀ v, SupportedOn (A.bandW v) (A.dg H v) := fun v =>
    (G.tiltRule.supportedOn_ratio_cut (G.ops H) (A.dcut v)).1.mono (F.zone_right v)
  have hsupp : ∀ v, SupportedOn (A.bandW v \ (A.dsk v).disk) (S v) := fun v =>
    SupportedOn.sum fun j _ => (supportedOn_weight (t.supportedOn_M H v _) (hg v)
      (A.bandW_inter_disk_subset_used v)).smul _
  have hrel : ∀ v, ((1 - δ : ℝ) : ℂ) • S v ≤ (κ' v).op * (κ' v).opᴴ ∧
      (κ' v).op * (κ' v).opᴴ ≤ ((1 + δ : ℝ) : ℂ) • S v := fun v => by
    have h1 := (hT v).order_ge
    have h2 := (hT v).order_le
    rw [diskCut_Q hD₀ H v] at h1 h2
    have hS' := (hord v).posDef.posSemidef
    obtain ⟨h3, h4⟩ := (hord v).comp (by linarith) (by linarith) (Real.exp_nonneg _)
      (n₄.trans (by linarith)) h1 h2
    exact ⟨(OrderOnSpins.smul_mono_left hS' (by linarith)).trans h3,
      h4.trans (OrderOnSpins.smul_mono_left hS' (by linarith))⟩
  have hz : ∀ v, A.bandW v ⊆ A.vtxBall v (A.r + 2 * A.D) := A.bandW_subset_vtxBall
  obtain ⟨c₁, c₂, c₃, c₄⟩ := disk_cones hzw hz
  let P : CutPass (Site L) q (Vtx A.n) δ ((A.m : ℝ) ^ 3) 1 :=
    F.pass (hL := hstep) hT S (fun v => thicken (A.bandW v) G.zw) (fun _ => 0) hsupp (fun v => (hrel v).1)
      (fun v => (hrel v).2) c₁ (fun v v' h _ => c₂ v v' h)
      (h₄ hM (use (by linarith)) hzw hz (fun v => (F.cut v).supp_ratio.1) (fun v => hstep.ratio_mem _ _)
        (fun v => (hT v).supp_T.subset) hTc (family_eq_tiltAmp F))
  have h8 : (1 : ℝ) ≤ (G.s : ℝ) ^ (1 / 8 : ℝ) := Real.one_le_rpow hs1 (by norm_num)
  have hhalf : Real.exp (-(G.s : ℝ) ^ (1 / 8 : ℝ)) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have := Real.add_one_le_exp ((G.s : ℝ) ^ (1 / 8 : ℝ))
    linarith
  have hfresh : ∀ v, P.Fresh v (A.dsk v).used {(A.dsk v).c} (Real.exp (-(G.s : ℝ) ^ (1 / 8 : ℝ))) := fun v =>
    (h₂ H A hD hM (use (by linarith)) (hT v) (P := P) rfl rfl rfl rfl
      (singleton_subset_iff.mpr (mem_sdiff.mpr (A.dsk v).center_notMem_used))
      (card_singleton _).le).mono n₇ hhalf
  let D' : DiskPass q A.sq δ ((A.m : ℝ) ^ 3) 1 (Real.exp (-(G.s : ℝ) ^ (1 / 8 : ℝ))) ρ :=
    { P with
      used := fun v => (A.dsk v).used
      x₀ := fun v => (A.dsk v).c
      Ξ := fun v => Fin (n v)
      a := a
      M := fun v j => t.M H v (ofRepl A v (ξ v j))
      a_nonneg := ha₀
      supp_M := fun v _ => t.supportedOn_M H v _
      zone_inter_subset := A.bandW_inter_disk_subset_used
      S_eq := fun _ => rfl
      fresh := hfresh
      squares := fun _ _ hx => sq_mem_around_of_mem_bandW hx
      diam_cone := fun v => (c₃ v).mono (by omega) }
  refine ⟨D', fun v j => ofRepl A v (ξ v j), rfl, rfl, rfl, rfl, rfl, rfl, diskCuts_RO hD₀ H,
    diskCuts_Rin hD₀ H, fun _ _ => rfl, fun v j i => ((ξ v j).2 i).2.2⟩

end GibbsDepth
