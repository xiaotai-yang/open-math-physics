import GibbsDepth.DiskOrder
import GibbsDepth.MeshLists

/-!
# Regularity of the parts of the replaced amplitude, and the opened disks

Every part of the replaced amplitude of `MeshAmplitude.lean` has the regular form `Z e^{-K/2} E` of Eq. (249),
see `SeamScales.part_regular`. This file bounds the errors `Z` and `E` for parts that meet at most two opened
disks. The bounds also hold after the similarity by a list of gates near these disks, for instance by the
ratios of the cuts.

**The proof.** The errors `E` and `Z` are products of the errors of the seams and of the errors of the base,
`Patchwork.norm_full_errors_le`.
* The errors of the seams: at each seam the exact evolution is compared with the restricted one, after the
  similarity by the later steps and by the given list. This is `LineGates.norm_evoDiff_le` for the time
  `s ^ (1 / 3)`. The steps at zero operators are left out, so only the seams in the two disks remain. See
  `SeamScales.norm_pull_evoDiff_le` and `SeamScales.norm_patch_errors_le`.
* The errors of the base: `oriented_errors` for the similarity by the steps at the seams and by the given
  list. See `exists_base_errors`.

**Results.** The conditions are `log s ≥ C₀ (1 + b)`, `t.Tight Cs`, which means `t.h₀ ≤ Cs s` and
`s ^ 5 ≤ Cs t.kw`, and `log m ≤ s ^ (1 / 8)` for the pitch `m` of the mesh. The constants depend only on the
range `ρ₀`, on the ratio `M` of the lengths and on `Cs`. There is no condition on the norms of the fields.
* `exists_part_errors`: the errors `Z` and `E` of a part, their inverses and adjoints are within
  `e^{-c s log s}` of one after the similarity by any list `m` with `t.GateList exc ξ V m R K`, where
  `R ≤ 30000 M² s` and `K = O(1 + b)`.
* `exists_cutRegular_opened`: the amplitude `t.M H v ξ` of an opened disk is regular at the boundary of the
  disk, `CutRegular`, for the Hamiltonian `openedHam` of the opened disk. `exists_openedRegular` is the form
  with the error `e^{-s}` for the first pass.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
open Schedule Assembly OrientedBase LineLists

/-! ### The errors of the seams after a similarity -/

namespace SeamScales
open RingData DiskData RingGeometry MeshData MeshLocality MeshLists

section Seams
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {t : SeamScales A} {b : ℝ}
  {H : Interaction L q ρ₀ b} {exc : Finset (Vtx A.n)} {ξ : ∀ v, Cfg (A.dsk v) q} {V : Finset (Vtx A.n)}
  {B : Finset (Site L) → Prop} [DecidablePred B] {Z X : Finset (Site L)} {Cs : ℕ} {m : List (Gate (Site L) q)}
  {R : ℕ} {K κ₀ : ℝ}

/-- The nonzero values of a part of the operators. -/
theorem kop_of_keep_ne (h : (t.ops exc ξ H).keep B Z ≠ 0) : B Z ∧ A.kop H exc ξ Z ≠ 0 ∧
    (t.ops exc ξ H).keep B Z = A.kop H exc ξ Z := by
  obtain ⟨h₁, h₂⟩ := MeshAmplitude.keep_ne_zero h
  exact ⟨h₁, h₂, Ops.keep_of_pos h₁⟩

/-- The nonzero seams of a part of the amplitude lie in the disks that the part meets. -/
theorem vtx_of_keep_ne (hB : ∀ Z, A.kop H exc ξ Z ≠ 0 → B Z → Z ⊆ X)
    (hX : ∀ v ∉ exc, v ∉ V → Disjoint X (A.dsk v).disk) (hZ : Z ∈ (t.seams exc ξ).seams)
    (h0 : (t.ops exc ξ H).keep B Z ≠ 0) : ∃ v ∈ V, Z ⊆ (A.dsk v).disk := by
  obtain ⟨h₁, h₂, -⟩ := kop_of_keep_ne h0
  obtain ⟨v, hv, ⟨x, hx⟩, h₃, -⟩ := exists_vtx_of_mem_seams hZ
  refine ⟨v, ?_, h₃⟩
  by_contra hvV
  exact disjoint_left.mp (hX v hv hvV) (hB Z h₂ h₁ hx) (h₃ hx)

/-- **Locality at a seam.** The difference of the exact and of the restricted evolution in the errors of the
patchwork of the seams, after the similarity by the later steps and by a list of gates near the junctions in
`V`. The nonzero atoms with `B` lie in `X`, and `X` meets no other opened disks than those in `V`. -/
theorem norm_pull_evoDiff_le (t : SeamScales A) (H : Interaction L q ρ₀ b) (hV : ∀ v ∈ V, v ∉ exc)
    (hV' : #V ≤ 2) (ht : t.Tight Cs) (hκ₀ : 0 ≤ κ₀)
    (hs : cellConst ρ₀ (770 * G.M ^ 2) 48 48 (40000 * G.M ^ 2) Cs κ₀ * (1 + b) ≤ Real.log G.s)
    (hB : ∀ Z, A.kop H exc ξ Z ≠ 0 → B Z → Z ⊆ X) (hX : ∀ v ∉ exc, v ∉ V → Disjoint X (A.dsk v).disk)
    (hv : Real.log (#X + 2) ≤ G.s) (hm : t.GateList exc ξ V m R K) (hR : 1536 * G.M ^ 2 * G.s + R ≤ margin G)
    (hK : seamPrice ρ₀ G.M Cs * b + K ≤ κ₀ * (1 + b)) {ν : ℝ → ℂ} (hν : RapidKernel ν) {a : Finset (Site L)}
    (ha : a ∈ (t.seams exc ξ).seams) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) {τ : ℝ}
    (hτ : |τ| ≤ (G.s : ℝ) ^ (1 / 3 : ℝ)) :
    ‖((t.seams exc ξ).patch ((t.ops exc ξ H).keep B)).pull hν (gprod m) (ginv m) a w
        (((t.seams exc ξ).patch ((t.ops exc ξ H).keep B)).evoDiff a w τ)‖ ≤
      Real.exp (-(lineRate ρ₀ * G.s * Real.log G.s)) * ‖(t.ops exc ξ H).keep B a‖ := by
  set k := (t.ops exc ξ H).keep B with hk
  set P := (t.seams exc ξ).patch k with hP
  by_cases h0 : k a = 0
  · rw [P.evoDiff_of_zero (a := a) h0, Patchwork.pull, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.zero_mul, norm_zero]
    positivity
  -- the later steps, without those at zero operators
  have hsub : (a :: P.after a).Sublist (t.seams exc ξ).seams := P.cons_after_sublist ha
  obtain ⟨N, hN, hN'⟩ := t.exists_gateList_seams (Cs := Cs) (B := B) (l := a :: P.after a)
    (g := P.tailGate hν a w) H hV hV' ht.h₀_le hsub (fun Z hZ => vtx_of_keep_ne hB hX (hsub.subset hZ))
    (fun Z hZ => P.tailGate_supp hν (hsub.subset hZ) w) (fun Z _ => P.tailGate_costLE hν a Z hw)
    (fun Z _ hZ0 => by
      have h₁ : P.gen ν Z = fun _ => 0 := by
        rw [Patchwork.gen]
        exact (congrArg (stepGen ν _) hZ0).trans (RegularAmplitude.stepGen_zero ν _)
      have h₂ : Z ≠ a := fun h => h0 (h ▸ hZ0)
      rw [Patchwork.tailGate, if_neg h₂, Patchwork.gate_op, h₁, RegularAmplitude.prop_zero_gen])
  have h₁ : gprod (P.tail hν a w ++ m) = gprod (N ++ m) := by
    rw [gprod_append, gprod_append, P.tail_eq_map hν ha, hN']
  rw [P.pull_gprod, h₁, ginv_congr h₁, mul_comm]
  exact (((hN.append hm hR).lineGates ht hκ₀ hs hV' hR hK).norm_evoDiff_le (H := H) (k := k) (W := X)
    (fun Y hY => (kop_of_keep_ne hY).2.2) (fun Y hY => hB Y (kop_of_keep_ne hY).2.1 (kop_of_keep_ne hY).1)
    hv ha w hτ).1

end Seams

end SeamScales

/-! ### The scalars in the errors -/

namespace MeshRegular

/-- The third root of the cell size is larger than the square of the eighth root. -/
theorem sq_root_le {s : ℕ} (hs : (1 : ℝ) ≤ s) : ((s : ℝ) ^ (1 / 8 : ℝ)) ^ 2 ≤ (s : ℝ) ^ (1 / 3 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hs (by norm_num)

/-- The sizes in terms of the eighth root `z` of the cell size. -/
theorem size_le {y z : ℝ} {m : ℕ} (hy : 1 ≤ y) (hyz : y ≤ z) (hm : 1 ≤ m) (hlm : Real.log m ≤ z) :
    y * (m : ℝ) ^ 2 ≤ Real.exp (3 * z) ∧ y * m ≤ Real.exp (3 * z) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h₁ : (m : ℝ) ≤ Real.exp z := (Real.log_le_iff_le_exp hm0).mp hlm
  have hzexp : z ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
  have h₂ : y * (m : ℝ) ^ 2 ≤ Real.exp (3 * z) := by
    calc y * (m : ℝ) ^ 2 ≤ Real.exp z * Real.exp z ^ 2 :=
          mul_le_mul (hyz.trans hzexp) (pow_le_pow_left₀ hm0.le h₁ 2) (by positivity) (Real.exp_pos _).le
      _ = Real.exp (3 * z) := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  refine ⟨h₂, le_trans ?_ h₂⟩
  have : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  gcongr

/-- The exponent in terms of the eighth root of the cell size. -/
theorem mul_log_le {s : ℕ} {z : ℝ} (hz0 : 0 ≤ z) (hz : z ^ 8 = s) (hlog : Real.log s ≤ 8 * z) :
    s * Real.log s ≤ 2903040 * Real.exp (3 * z) := by
  have h₅ := Real.pow_div_factorial_le_exp z hz0 9
  have h₆ : ((9 : ℕ).factorial : ℝ) = 362880 := by norm_num [Nat.factorial]
  rw [h₆, div_le_iff₀ (by norm_num)] at h₅
  have h₇ : Real.exp z ≤ Real.exp (3 * z) := Real.exp_le_exp.mpr (by linarith)
  calc (s : ℝ) * Real.log s ≤ s * (8 * z) := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg s)
    _ = 8 * z ^ 9 := by rw [← hz]; ring
    _ ≤ 8 * (Real.exp z * 362880) := by linarith
    _ ≤ 2903040 * Real.exp (3 * z) := by linarith

/-- The double exponential of the time beats the norms. -/
theorem crude_le {κ₂ F z T l a S c c₀ : ℝ} (hκ₂ : 0 ≤ κ₂) (hF0 : 0 ≤ F) (hz4 : 4 ≤ z)
    (hzA : 5 * (κ₂ + 2 * F + 2903040) ≤ z) (hT : z ^ 2 ≤ T) (hl0 : 0 ≤ l)
    (hl : l ≤ 2903040 * Real.exp (3 * z)) (ha : a ≤ Real.exp (3 * z)) (hS : S ≤ Real.exp (3 * z))
    (hc : c ≤ Real.exp (κ₂ * a)) (hc₀ : c₀ ≤ 1) :
    c * Real.exp (2 * F * S - 1 / 5 * Real.exp T) ≤ Real.exp (-(c₀ * l)) := by
  have hE : 0 < Real.exp (3 * z) := Real.exp_pos _
  have h₆ : (κ₂ + 2 * F + 2903040) * Real.exp (3 * z) ≤ 1 / 5 * Real.exp T := by
    have h₇ : Real.exp (3 * z) * z ≤ Real.exp T := by
      calc Real.exp (3 * z) * z ≤ Real.exp (3 * z) * Real.exp z :=
            mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp z]) hE.le
        _ = Real.exp (4 * z) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ _ := Real.exp_le_exp.mpr (le_trans (by nlinarith) hT)
    have h₈ : Real.exp (3 * z) * (5 * (κ₂ + 2 * F + 2903040)) ≤ Real.exp (3 * z) * z :=
      mul_le_mul_of_nonneg_left hzA hE.le
    linarith
  calc c * Real.exp (2 * F * S - 1 / 5 * Real.exp T)
      ≤ Real.exp (κ₂ * a) * Real.exp (2 * F * S - 1 / 5 * Real.exp T) :=
        mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
    _ = Real.exp (κ₂ * a + (2 * F * S - 1 / 5 * Real.exp T)) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by
        have h₈ : κ₂ * a ≤ κ₂ * Real.exp (3 * z) := mul_le_mul_of_nonneg_left ha hκ₂
        have h₉ : 2 * F * S ≤ 2 * F * Real.exp (3 * z) := mul_le_mul_of_nonneg_left hS (by positivity)
        have h₁₀ : c₀ * l ≤ l := mul_le_of_le_one_left hl0 hc₀
        linarith)

/-- The exponential of a small error. -/
theorem exp_small_le {F z l S e c₀ : ℝ} (hF0 : 0 ≤ F) (hz1 : 1 ≤ z) (hzF : 6 * F ≤ z) (hzc : 8 ≤ c₀ * z)
    (hc0 : 0 < c₀) (hzl : z ^ 2 ≤ l) (hS0 : 0 ≤ S) (hS : S ≤ Real.exp (3 * z)) (he0 : 0 ≤ e)
    (he : e ≤ 3 * Real.exp (-(c₀ * l))) : Real.exp (F * e * S) - 1 ≤ Real.exp (-(c₀ / 2 * l)) := by
  have hE : 0 < Real.exp (3 * z) := Real.exp_pos _
  have h₉ : 6 * F * Real.exp (3 * z) ≤ Real.exp (c₀ / 2 * l) := by
    calc 6 * F * Real.exp (3 * z) ≤ Real.exp z * Real.exp (3 * z) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp z]) hE.le
      _ = Real.exp (4 * z) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by
          have a₃ : c₀ / 2 * z ^ 2 ≤ c₀ / 2 * l := mul_le_mul_of_nonneg_left hzl (by positivity)
          nlinarith)
  have hu0 : 0 ≤ F * e * S := by positivity
  have h₁₀ : 2 * (F * e * S) ≤ Real.exp (-(c₀ / 2 * l)) := by
    have a₁ : F * e * S ≤ F * (3 * Real.exp (-(c₀ * l))) * Real.exp (3 * z) :=
      mul_le_mul (mul_le_mul_of_nonneg_left he hF0) hS hS0 (by positivity)
    calc 2 * (F * e * S) ≤ 6 * F * Real.exp (3 * z) * Real.exp (-(c₀ * l)) := by linarith
      _ ≤ Real.exp (c₀ / 2 * l) * Real.exp (-(c₀ * l)) := mul_le_mul_of_nonneg_right h₉ (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hl0 : 0 ≤ l := (sq_nonneg z).trans hzl
  have h₁₁ : F * e * S ≤ 1 := by
    have : Real.exp (-(c₀ / 2 * l)) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have : 0 ≤ c₀ / 2 * l := by positivity
      linarith)
    linarith
  have h₁₂ := Real.abs_exp_sub_one_le (x := F * e * S) (by rwa [abs_of_nonneg hu0])
  rw [abs_of_nonneg hu0] at h₁₂
  exact ((le_abs_self _).trans h₁₂).trans h₁₀

/-- **The errors of the seams.** The time is `s ^ (1 / 3)`. The total slope is at most `y m ^ 2`, and the
condition number of the similarity is at most `e ^ {κ₂ y m}`, where `m` is the pitch of the mesh with
`log m ≤ s ^ (1 / 8)`. -/
theorem exists_errBound_le {κ₂ c₁ : ℝ} (hκ₂ : 0 ≤ κ₂) (hc₁ : 0 < c₁) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ {y S c : ℝ} {s m : ℕ}, 1 ≤ y → C₀ * y ≤ Real.log s → 1 ≤ m → Real.log m ≤ (s : ℝ) ^ (1 / 8 : ℝ) →
      0 ≤ S → S ≤ y * (m : ℝ) ^ 2 → 0 ≤ c → c ≤ Real.exp (κ₂ * (y * m)) →
        Patchwork.errBound S (Real.exp (-(c₁ * s * Real.log s))) ((s : ℝ) ^ (1 / 3 : ℝ)) c ≤
          Real.exp (-(min c₁ 1 / 2 * (s * Real.log s))) := by
  have hF0 : 0 ≤ flowConst := flowConst_nonneg
  have hc0 : 0 < min c₁ 1 := lt_min hc₁ one_pos
  have hc01 : min c₁ 1 ≤ 1 := min_le_right c₁ 1
  have hc02 : min c₁ 1 ≤ c₁ := min_le_left c₁ 1
  generalize min c₁ 1 = c₀ at *
  have hcz : 0 ≤ 8 / c₀ := by positivity
  have hZ1 : 1 ≤ 8 + 5 * (κ₂ + 2 * flowConst + 2903040) + 8 / c₀ + 6 * flowConst := by linarith
  obtain ⟨Z₀, hZ₀⟩ : ∃ Z₀ : ℝ, Z₀ = 8 + 5 * (κ₂ + 2 * flowConst + 2903040) + 8 / c₀ + 6 * flowConst :=
    ⟨_, rfl⟩
  rw [← hZ₀] at hZ1
  refine ⟨8 * Z₀, by linarith, ?_⟩
  intro y S c s m hy hs hm hlm hS0 hS hc hcm
  obtain ⟨hs0, hz8, hz, hlog⟩ := DiskOrder.root_spec (s := s) (Z := Z₀ * y) (by nlinarith) (by linarith)
  have h₅ := fun h => sq_root_le (s := s) h
  rw [Patchwork.errBound]
  generalize (s : ℝ) ^ (1 / 8 : ℝ) = z at *
  generalize (s : ℝ) ^ (1 / 3 : ℝ) = T at *
  have hyz : y ≤ z := (le_mul_of_one_le_left (by linarith) hZ1).trans hz
  have hZz : Z₀ ≤ z := (le_mul_of_one_le_right (by linarith) hy).trans hz
  rw [hZ₀] at hZz
  have hz8' : 8 ≤ z := by linarith
  have hs1 : (1 : ℝ) ≤ s := by rw [← hz8]; exact one_le_pow₀ (by linarith)
  have hlog1 : 1 ≤ Real.log s := by nlinarith
  obtain ⟨h₂, h₃⟩ := size_le hy hyz hm hlm
  have h₄ := mul_log_le (by linarith) hz8 hlog
  have hzl : z ^ 2 ≤ s * Real.log s := by
    calc z ^ 2 ≤ z ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ = s := hz8
      _ ≤ s * Real.log s := le_mul_of_one_le_right hs0.le hlog1
  have hl0 : 0 ≤ s * Real.log s := by positivity
  have h₇ := crude_le hκ₂ hF0 (by linarith) (by linarith) (h₅ hs1) hl0 h₄ h₃ (hS.trans h₂) hcm hc01
  have h₈ : Real.exp (-(c₁ * s * Real.log s)) ≤ Real.exp (-(c₀ * (s * Real.log s))) := Real.exp_le_exp.mpr (by
    have h₉ := mul_le_mul_of_nonneg_right hc02 hl0
    linarith)
  refine exp_small_le hF0 (by linarith) (by linarith) ?_ hc0 hzl hS0 (hS.trans h₂) (by positivity)
    (by linarith)
  have h₉ : 8 / c₀ ≤ z := by linarith
  rwa [div_le_iff₀' hc0] at h₉

end MeshRegular

namespace SeamScales
open RingData DiskData RingGeometry MeshData MeshLocality MeshLists MeshRegular

section Seams
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {t : SeamScales A} {b : ℝ}
  {H : Interaction L q ρ₀ b} {exc : Finset (Vtx A.n)} {ξ : ∀ v, Cfg (A.dsk v) q} {V : Finset (Vtx A.n)}
  {B : Finset (Site L) → Prop} [DecidablePred B] {Z X : Finset (Site L)} {Cs : ℕ} {m : List (Gate (Site L) q)}
  {R : ℕ} {K κ₀ : ℝ}

/-- **The total slope of the seams** in a part of the amplitude. -/
theorem sum_slope_le (t : SeamScales A) (H : Interaction L q ρ₀ b) (exc : Finset (Vtx A.n))
    (ξ : ∀ v, Cfg (A.dsk v) q) (hB : ∀ Z, A.kop H exc ξ Z ≠ 0 → B Z → Z ⊆ X) :
    ∑ a ∈ ((t.seams exc ξ).patch ((t.ops exc ξ H).keep B)).anchors,
      ‖((t.seams exc ξ).patch ((t.ops exc ξ H).keep B)).k a‖ ≤ #X * b := by
  classical
  set k := (t.ops exc ξ H).keep B with hk
  have h₁ : ∀ a ∈ ((t.seams exc ξ).patch k).anchors, a ∈ G.order := fun a ha =>
    (mem_seams.mp (Schedule.mem_anchors.mp ha)).1
  change ∑ a ∈ ((t.seams exc ξ).patch k).anchors, ‖k a‖ ≤ _
  have h₂ : ∑ a ∈ ((t.seams exc ξ).patch k).anchors, ‖k a‖ =
      ∑ a ∈ ((t.seams exc ξ).patch k).anchors with k a ≠ 0, ‖k a‖ := by
    rw [sum_filter]
    exact sum_congr rfl fun a _ => by by_cases h : k a = 0 <;> simp [h]
  rw [h₂]
  refine (sum_le_sum fun a ha => ?_).trans (CorridorChambers.sum_norm_term_le H fun a ha => ?_)
  · exact norm_keep_le t H exc ξ B (G.mem_order.mp (h₁ a (mem_filter.mp ha).1)).2
  · obtain ⟨h₃, h₄⟩ := mem_filter.mp ha
    obtain ⟨h₅, h₆, -⟩ := kop_of_keep_ne h₄
    rw [inter_eq_left.mpr (hB a h₆ h₅)]
    exact G.nonempty_of_lev_pos (G.mem_order.mp (h₁ a h₃)).1

/-- **The errors of the seams after the similarity by a list of gates.** -/
theorem norm_patch_errors_le (t : SeamScales A) (H : Interaction L q ρ₀ b) (hV : ∀ v ∈ V, v ∉ exc)
    (hV' : #V ≤ 2) (ht : t.Tight Cs) (hκ₀ : 0 ≤ κ₀)
    (hs : cellConst ρ₀ (770 * G.M ^ 2) 48 48 (40000 * G.M ^ 2) Cs κ₀ * (1 + b) ≤ Real.log G.s)
    (hB : ∀ Z, A.kop H exc ξ Z ≠ 0 → B Z → Z ⊆ X) (hX : ∀ v ∉ exc, v ∉ V → Disjoint X (A.dsk v).disk)
    (hv : Real.log (#X + 2) ≤ G.s) (hm : t.GateList exc ξ V m R K) (hR : 1536 * G.M ^ 2 * G.s + R ≤ margin G)
    (hK : seamPrice ρ₀ G.M Cs * b + K ≤ κ₀ * (1 + b)) :
    ∀ Y ∈ [((t.seams exc ξ).patch ((t.ops exc ξ H).keep B)).E,
      ((t.seams exc ξ).patch ((t.ops exc ξ H).keep B)).Einv,
      ((t.seams exc ξ).patch ((t.ops exc ξ H).keep B)).Eᴴ,
      ((t.seams exc ξ).patch ((t.ops exc ξ H).keep B)).Einvᴴ,
      ((t.seams exc ξ).patch ((t.ops exc ξ H).keep B)).Z,
      ((t.seams exc ξ).patch ((t.ops exc ξ H).keep B)).Zᴴ], ‖ginv m * (Y - 1) * gprod m‖ ≤
        Patchwork.errBound (∑ a ∈ ((t.seams exc ξ).patch ((t.ops exc ξ H).keep B)).anchors,
            ‖((t.seams exc ξ).patch ((t.ops exc ξ H).keep B)).k a‖)
          (Real.exp (-(lineRate ρ₀ * G.s * Real.log G.s))) ((G.s : ℝ) ^ (1 / 3 : ℝ))
          (‖gprod m‖ * ‖ginv m‖) := by
  set P := (t.seams exc ξ).patch ((t.ops exc ξ H).keep B) with hP
  have hX' := gprod_mul_ginv m
  have hT : (0 : ℝ) ≤ (G.s : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have key : ∀ {m : List (Gate (Site L) q)}, t.GateList exc ξ V m R K → ∀ {ν : ℝ → ℂ} (hν : RapidKernel ν),
      ∀ a ∈ P.order, ∀ w ∈ Set.Icc (0 : ℝ) 1, ∀ τ, |τ| ≤ (G.s : ℝ) ^ (1 / 3 : ℝ) →
        ‖P.pull hν (gprod m) (ginv m) a w (P.evoDiff a w τ)‖ ≤
          Real.exp (-(lineRate ρ₀ * G.s * Real.log G.s)) * ‖P.k a‖ := fun hm ν hν a ha w hw τ hτ =>
    t.norm_pull_evoDiff_le H hV hV' ht hκ₀ hs hB hX hv hm hR hK hν ha hw hτ
  obtain ⟨h1, h2⟩ := P.norm_right_error_le hX' hT (key hm rapid_F)
  obtain ⟨h3, h4⟩ := P.norm_left_error_le hX' hT (key hm rapid_A)
  have e1 : gprod (m.map fun g => g.adj.symm) = (ginv m)ᴴ := by rw [conjTranspose_ginv, ← gprod_map_symm]
  have e2 : ginv (m.map fun g => g.adj.symm) = (gprod m)ᴴ := by rw [conjTranspose_gprod, ← ginv_map_symm]
  obtain ⟨h5, h6⟩ := P.norm_right_error_adjoint_le hX' hT fun a ha w hw τ hτ => by
    rw [← e1, ← e2]
    exact key hm.adjSymm rapid_F a ha w hw τ hτ
  intro Y hY
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hY
  rcases hY with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [h1, h2, h5, h6, h3, h4]

/-- The three lists of steps at the seams, without the steps at zero operators. -/
theorem exists_gateList_steps (t : SeamScales A) (H : Interaction L q ρ₀ b) (hV : ∀ v ∈ V, v ∉ exc)
    (hV' : #V ≤ 2) (hh : t.h₀ ≤ Cs * G.s) (hB : ∀ Z, A.kop H exc ξ Z ≠ 0 → B Z →
      Z ⊆ X) (hX : ∀ v ∉ exc, v ∉ V → Disjoint X (A.dsk v).disk) :
    ∀ s ∈ [((t.seams exc ξ).patch ((t.ops exc ξ H).keep B)).rightGates,
      ((t.seams exc ξ).patch ((t.ops exc ξ H).keep B)).rightGatesAdj,
      ((t.seams exc ξ).patch ((t.ops exc ξ H).keep B)).leftGates],
      ∃ N, t.GateList exc ξ V N (1536 * G.M ^ 2 * G.s) (seamPrice ρ₀ G.M Cs * b) ∧ gprod N = gprod s := by
  set k := (t.ops exc ξ H).keep B with hk
  set P := (t.seams exc ξ).patch k with hP
  have hvtx : ∀ Z ∈ P.order, k Z ≠ 0 → ∃ v ∈ V, Z ⊆ (A.dsk v).disk := fun Z hZ => vtx_of_keep_ne hB hX hZ
  have hone : ∀ {ν : ℝ → ℂ} (hν : RapidKernel ν), ∀ Z ∈ P.order, k Z = 0 → (P.gate hν Z).op = 1 :=
    fun {ν} hν Z _ hZ0 => by
      have h₁ : P.gen ν Z = fun _ => 0 := by
        rw [Patchwork.gen]
        exact (congrArg (stepGen ν _) hZ0).trans (RegularAmplitude.stepGen_zero ν _)
      rw [Patchwork.gate_op, h₁, RegularAmplitude.prop_zero_gen]
  have hl : P.order.Sublist (t.seams exc ξ).seams := List.Sublist.refl _
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact t.exists_gateList_seams (B := B) H hV hV' hh hl hvtx (fun Z hZ => P.gate_supp_subset rapid_F hZ)
      (fun Z _ => P.gate_costLE rapid_F Z) (hone rapid_F)
  · refine t.exists_gateList_seams (B := B) (g := fun a => (P.gate rapid_F a).adj.symm) H hV hV' hh hl hvtx
      (fun Z hZ => P.gate_supp_subset rapid_F hZ) (fun Z _ => (P.gate_costLE rapid_F Z).adj.symm)
      fun Z hZ hZ0 => ?_
    have h₁ := hone rapid_F Z hZ hZ0
    have h₂ : (P.gate rapid_F Z).inv = 1 := by
      have h₃ := (P.gate rapid_F Z).op_inv
      rwa [h₁, Matrix.one_mul] at h₃
    change ((P.gate rapid_F Z).inv)ᴴ = 1
    rw [h₂, conjTranspose_one]
  · exact t.exists_gateList_seams (B := B) H hV hV' hh hl hvtx (fun Z hZ => P.gate_supp_subset rapid_A hZ)
      (fun Z _ => P.gate_costLE rapid_A Z) (hone rapid_A)

end Seams

end SeamScales

section
open MeshData SeamScales MeshRegular MeshLists MeshLocality

namespace MeshRegular

/-- The product of two small relative errors. -/
theorem combine_le {e₁ e₂ c₁ c₂ l : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h₁ : e₁ ≤ Real.exp (-(c₁ * l))) (h₂ : e₂ ≤ Real.exp (-(c₂ * l))) (h0' : 0 ≤ e₂)
    (hl : 4 / min c₁ c₂ ≤ l) : (1 + e₁) * (1 + e₂) - 1 ≤ Real.exp (-(min c₁ c₂ / 2 * l)) := by
  have hc : 0 < min c₁ c₂ := lt_min hc₁ hc₂
  have hc' : min c₁ c₂ ≤ c₁ := min_le_left _ _
  have hc'' : min c₁ c₂ ≤ c₂ := min_le_right _ _
  generalize min c₁ c₂ = c at *
  have hl' : 4 ≤ c * l := by rwa [div_le_iff₀' hc] at hl
  have hl0 : 0 ≤ l := by
    by_contra h
    nlinarith
  have a₁ : e₁ ≤ Real.exp (-(c * l)) := h₁.trans (Real.exp_le_exp.mpr (by
    have := mul_le_mul_of_nonneg_right hc' hl0; linarith))
  have a₂ : e₂ ≤ Real.exp (-(c * l)) := h₂.trans (Real.exp_le_exp.mpr (by
    have := mul_le_mul_of_nonneg_right hc'' hl0; linarith))
  have a₃ : Real.exp (-(c * l)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have a₄ : 3 ≤ Real.exp (c / 2 * l) := by
    have := Real.add_one_le_exp (c / 2 * l)
    linarith
  have hE := Real.exp_pos (-(c * l))
  calc (1 + e₁) * (1 + e₂) - 1 = e₁ + e₂ + e₁ * e₂ := by ring
    _ ≤ 3 * Real.exp (-(c * l)) := by
        have : e₁ * e₂ ≤ Real.exp (-(c * l)) * 1 := mul_le_mul a₁ (a₂.trans a₃) h0' hE.le
        linarith
    _ ≤ Real.exp (c / 2 * l) * Real.exp (-(c * l)) := mul_le_mul_of_nonneg_right a₄ hE.le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- **The number of sites.** A region with at most `m ^ 2` sites, where `log m ≤ s ^ (1 / 8)`. -/
theorem log_card_le {n m s : ℕ} (hm : 1 ≤ m) (hs : 24 ≤ Real.log s) (hlm : Real.log m ≤ (s : ℝ) ^ (1 / 8 : ℝ))
    (hn : n ≤ m ^ 2) : Real.log (n + 2) ≤ s := by
  obtain ⟨-, hz8, hz3, -⟩ := DiskOrder.root_spec (s := s) (Z := 3) (by norm_num) (by linarith)
  generalize (s : ℝ) ^ (1 / 8 : ℝ) = z at *
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h₅ : (n : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast hn
  have h₆ : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast Nat.one_le_pow _ _ hm
  have h₄ : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have h₇ : Real.exp (2 * Real.log m) = (m : ℝ) ^ 2 := by
    rw [two_mul, Real.exp_add, Real.exp_log hm0]; ring
  rw [Real.log_le_iff_le_exp (by positivity)]
  calc (n + 2 : ℝ) ≤ Real.exp (2 * Real.log m) * 3 := by rw [h₇]; linarith
    _ ≤ Real.exp (2 * Real.log m) * Real.exp 2 := mul_le_mul_of_nonneg_left h₄ (Real.exp_pos _).le
    _ = Real.exp (2 * Real.log m + 2) := (Real.exp_add _ _).symm
    _ ≤ Real.exp s := Real.exp_le_exp.mpr (by
        rw [← hz8]
        calc 2 * Real.log m + 2 ≤ 3 * z := by linarith
          _ ≤ z ^ 2 := by nlinarith
          _ ≤ z ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num))

end MeshRegular

/-- **The errors of the base** of a part of the replaced amplitude, after the similarity by a list of gates.
-/
theorem exists_base_errors (ρ₀ M : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) : ∃ C₀ c : ℝ, 1 ≤ C₀ ∧ 0 < c ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q ρ₀ b) {G : Scales L ρ₀} {A : MeshData G}
      (t : SeamScales A) {exc : Finset (Vtx A.n)} {ξ : ∀ v, Cfg (A.dsk v) q}, G.M = M →
      C₀ * (1 + b) ≤ Real.log G.s → ∀ {B : Finset (Site L) → Prop} [DecidablePred B] {X : Finset (Site L)},
        (∀ Z, A.kop H exc ξ Z ≠ 0 → B Z → Z ⊆ X) → Real.log (#X + 2) ≤ G.s →
        ∀ {N : List (Gate (Site L) q)}, AlongLines N X (κ * (1 + b)) G.s →
          ∀ Y ∈ [((G.work H).withOps ((t.seams exc ξ).base ((t.ops exc ξ H).keep B))).errorOf
              (G.tiltRule.gate ((t.seams exc ξ).base ((t.ops exc ξ H).keep B))),
            ((G.work H).withOps ((t.seams exc ξ).base ((t.ops exc ξ H).keep B))).errorOfInv
              (G.tiltRule.gate ((t.seams exc ξ).base ((t.ops exc ξ H).keep B))),
            (((G.work H).withOps ((t.seams exc ξ).base ((t.ops exc ξ H).keep B))).errorOf
              (G.tiltRule.gate ((t.seams exc ξ).base ((t.ops exc ξ H).keep B))))ᴴ,
            (((G.work H).withOps ((t.seams exc ξ).base ((t.ops exc ξ H).keep B))).errorOfInv
              (G.tiltRule.gate ((t.seams exc ξ).base ((t.ops exc ξ H).keep B))))ᴴ,
            ((G.work H).withOps ((t.seams exc ξ).base ((t.ops exc ξ H).keep B))).Z,
            ((G.work H).withOps ((t.seams exc ξ).base ((t.ops exc ξ H).keep B))).Zᴴ],
          ‖ginv N * (Y - 1) * gprod N‖ ≤ Real.exp (-(c * (G.s * Real.log G.s))) := by
  obtain ⟨C₂, c₂, hC₂, hc₂, h₂⟩ := oriented_errors ρ₀ M hκ
  have p₁ : 0 ≤ 4 / c₂ := by positivity
  refine ⟨C₂ + 4 / c₂, c₂ / 2, by linarith, by positivity, ?_⟩
  intro L q _ b H G A t exc ξ hM hs B _ X hB hv N hN
  have hb := WeightedEvolution.strength_nonneg H
  have hs₂ : C₂ * (1 + b) ≤ Real.log G.s := (mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans hs
  have hs₄ : 4 / c₂ ≤ Real.log G.s := (le_mul_of_one_le_right p₁ (by linarith)).trans
    ((mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans hs)
  set H' := H.only (t.BaseTerm exc ξ B) with hH'
  have h₅ : (t.seams exc ξ).base ((t.ops exc ξ H).keep B) = G.ops H' := t.base_keep_eq H exc ξ B
  have h₆ := h₂ H' G hM hs₂ (X := X) (fun Z hZ => by
    by_cases h : t.BaseTerm exc ξ B Z
    · rw [hH', Interaction.only_term_of_pos h] at hZ
      refine hB Z ?_ h.2.1
      rw [kop_of_kept (H.range Z hZ) h.2.2]
      exact hZ
    · exact absurd (Interaction.only_term_of_neg h) hZ) hN
  have f₁ : ((G.work H).withOps (G.ops H')).Z = gprod (gatesOf (G.leftErr H')) := by
    rw [G.gprod_leftErr]; rfl
  have f₂ : ((G.work H).withOps (G.ops H')).errorOf (G.tiltRule.gate (G.ops H')) =
      gprod (gatesOf (G.rightErr H')) := by
    rw [G.gprod_rightErr]; rfl
  have f₃ : ((G.work H).withOps (G.ops H')).errorOfInv (G.tiltRule.gate (G.ops H')) =
      ginv (gatesOf (G.rightErr H')) := by
    have h2 := ((G.work H).withOps (G.ops H')).errorOf_mul_errorOfInv (G.tiltRule.gate (G.ops H'))
    rwa [f₂, gprod_mul_eq_iff, Matrix.mul_one] at h2
  intro Y hY
  rw [h₅, f₁, f₂, f₃] at hY
  refine (h₆ Y hY).trans ?_
  have hX2 : Real.log #X ≤ G.s := by
    rcases Nat.eq_zero_or_pos #X with h | h
    · rw [h, Nat.cast_zero, Real.log_zero]; exact Nat.cast_nonneg _
    · exact (Real.log_le_log (by exact_mod_cast h) (by linarith)).trans hv
  refine le_trans (sub_le_sub_right (Real.exp_le_exp.mpr ?_) 1)
    (DiskOrder.exp_card_sub_one_le hc₂ G.s_pos hX2 hs₄)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_image_le) (Real.exp_pos _).le

/-- **The errors of all parts of the replaced amplitude**, Eq. (249). Take the atoms that satisfy `B`, and let
the nonzero ones lie in the region `X`. The region meets at most two opened disks, those at the junctions in
`V`. Let `m` be a list of gates near these junctions, with cones of radius `O(s)` and with costs `O(1 + b)`
per unit length. Then the errors `Z` and `E` of the regular form of this part, their inverses and their
adjoints are close to one after the similarity by `m`. The constants depend only on the range, on the ratio
`M` of the lengths and on the constants in the conditions on the seams and on the list. The norms of the
fields do not matter. -/
theorem exists_part_errors (ρ₀ M Cs : ℕ) {κ₁ : ℝ} (hκ₁ : 0 ≤ κ₁) : ∃ C₀ c : ℝ, 1 ≤ C₀ ∧ 0 < c ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q ρ₀ b) {G : Scales L ρ₀} {A : MeshData G}
      (t : SeamScales A) {exc : Finset (Vtx A.n)} {ξ : ∀ v, Cfg (A.dsk v) q} {V : Finset (Vtx A.n)}, G.M = M →
      C₀ * (1 + b) ≤ Real.log G.s → t.Tight Cs → Real.log A.m ≤ (G.s : ℝ) ^ (1 / 8 : ℝ) →
      (∀ v ∈ V, v ∉ exc) → #V ≤ 2 → ∀ {B : Finset (Site L) → Prop} [DecidablePred B] {X : Finset (Site L)},
        (∀ Z, A.kop H exc ξ Z ≠ 0 → B Z → Z ⊆ X) → (∀ v ∉ exc, v ∉ V → Disjoint X (A.dsk v).disk) →
        #X ≤ A.m ^ 2 → ∀ {m : List (Gate (Site L) q)} {R : ℕ} {K : ℝ}, t.GateList exc ξ V m R K →
          R ≤ 30000 * M ^ 2 * G.s → K ≤ κ₁ * (1 + b) →
          ∀ Y ∈ [(G.work H).fullE (t.seams exc ξ) G.tiltRule ((t.ops exc ξ H).keep B),
              (G.work H).fullEinv (t.seams exc ξ) G.tiltRule ((t.ops exc ξ H).keep B),
              ((G.work H).fullE (t.seams exc ξ) G.tiltRule ((t.ops exc ξ H).keep B))ᴴ,
              ((G.work H).fullEinv (t.seams exc ξ) G.tiltRule ((t.ops exc ξ H).keep B))ᴴ,
              (G.work H).fullZ (t.seams exc ξ) ((t.ops exc ξ H).keep B),
              ((G.work H).fullZ (t.seams exc ξ) ((t.ops exc ξ H).keep B))ᴴ],
            ‖ginv m * (Y - 1) * gprod m‖ ≤ Real.exp (-(c * (G.s * Real.log G.s))) := by
  have hsp := seamPrice_nonneg ρ₀ M Cs
  obtain ⟨κ₀, hκ₀⟩ : ∃ κ₀, κ₀ = seamPrice ρ₀ M Cs + κ₁ := ⟨_, rfl⟩
  have hκ₀0 : 0 ≤ κ₀ := by rw [hκ₀]; positivity
  obtain ⟨C₁, hC₁, h₁⟩ := exists_errBound_le (κ₂ := 20 * κ₁) (by positivity) (lineRate_pos ρ₀)
  obtain ⟨C₂, c₂, hC₂, hc₂, h₂⟩ := exists_base_errors ρ₀ M (κ := (1 + 2 * (40000 * M ^ 2 : ℕ) + 48) * κ₀)
    (by positivity)
  have hc₁ : 0 < min (lineRate ρ₀) 1 / 2 := by have := lineRate_pos ρ₀; positivity
  obtain ⟨c₁, hc₁e⟩ : ∃ c₁, c₁ = min (lineRate ρ₀) 1 / 2 := ⟨_, rfl⟩
  rw [← hc₁e] at hc₁
  have hc0 : 0 < min c₁ c₂ := lt_min hc₁ hc₂
  have p₂ : 0 ≤ 4 / min c₁ c₂ := by positivity
  obtain ⟨C₃, hC₃⟩ : ∃ C₃, C₃ = cellConst ρ₀ (770 * M ^ 2) 48 48 (40000 * M ^ 2) Cs κ₀ := ⟨_, rfl⟩
  have p₃ := abs_nonneg C₃
  refine ⟨C₁ + C₂ + |C₃| + 4 / min c₁ c₂ + 24, min c₁ c₂ / 2, by linarith, by positivity, ?_⟩
  intro L q _ b H G A t exc ξ V hM hs ht hm hV hV' B _ X hB hX hXm m R K hml hR hK
  subst hM
  have hb := WeightedEvolution.strength_nonneg H
  -- the constants
  have hs' : ∀ {C : ℝ}, C ≤ C₁ + C₂ + |C₃| + 4 / min c₁ c₂ + 24 → C * (1 + b) ≤ Real.log G.s := fun h =>
    (mul_le_mul_of_nonneg_right h (by linarith)).trans hs
  have hs₁ := hs' (C := C₁) (by linarith)
  have hs₂ := hs' (C := C₂) (by linarith)
  have hs₃ := hs' (C := C₃) (by linarith [le_abs_self C₃])
  have hs₅ : 4 / min c₁ c₂ ≤ Real.log G.s :=
    (le_mul_of_one_le_right p₂ (by linarith)).trans (hs' (by linarith))
  have hs₆ : 24 ≤ Real.log G.s := (le_mul_of_one_le_right (by norm_num) (by linarith)).trans
    (hs' (by linarith))
  rw [hC₃] at hs₃
  -- the sizes
  have hm1 : 1 ≤ A.m := by have := A.sizes; omega
  have hs1 : (1 : ℝ) ≤ G.s := by exact_mod_cast G.s_pos
  have hv : Real.log (#X + 2) ≤ G.s := log_card_le hm1 hs₆ hm hXm
  have hmar : 1536 * G.M ^ 2 * G.s + R ≤ margin G := by
    have : 1536 * G.M ^ 2 * G.s + 30000 * G.M ^ 2 * G.s ≤ margin G := by
      rw [margin, ← Nat.add_mul, ← Nat.add_mul]; gcongr; norm_num
    omega
  have hKb : seamPrice ρ₀ G.M Cs * b + K ≤ κ₀ * (1 + b) := by
    have : seamPrice ρ₀ G.M Cs * b ≤ seamPrice ρ₀ G.M Cs * (1 + b) :=
      mul_le_mul_of_nonneg_left (by linarith) hsp
    rw [hκ₀, add_mul]; linarith
  have hsl : (Real.log G.s : ℝ) ≤ G.s * Real.log G.s := le_mul_of_one_le_left (by linarith) hs1
  have hXm' : (#X : ℝ) ≤ (A.m : ℝ) ^ 2 := by exact_mod_cast hXm
  -- the total slope, and the norms of the products
  have hS : (#X : ℝ) * b ≤ (1 + b) * (A.m : ℝ) ^ 2 := by
    calc (#X : ℝ) * b ≤ (A.m : ℝ) ^ 2 * (1 + b) := mul_le_mul hXm' (by linarith) hb (by positivity)
      _ = _ := by ring
  have hcond : ‖gprod m‖ * ‖ginv m‖ ≤ Real.exp (20 * κ₁ * ((1 + b) * A.m)) := by
    obtain ⟨h₃, h₄⟩ := hml.norm_le
    calc ‖gprod m‖ * ‖ginv m‖ ≤ Real.exp (10 * K * A.m) * Real.exp (10 * K * A.m) :=
          mul_le_mul h₃ h₄ (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (20 * K * A.m) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by
          have h₅ : K * (A.m : ℝ) ≤ κ₁ * (1 + b) * A.m := mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _)
          linarith)
  intro Y hY
  refine (Patchwork.norm_full_errors_le (e₁ := Real.exp (-(c₁ * (G.s * Real.log G.s))))
    (e₂ := Real.exp (-(c₂ * (G.s * Real.log G.s)))) (fun Y hY => ?_) (fun s hs => ?_) Y hY).trans
      (combine_le hc₁ hc₂ le_rfl le_rfl (Real.exp_pos _).le (hs₅.trans hsl))
  · -- the errors of the seams
    refine (t.norm_patch_errors_le H hV hV' ht hκ₀0 hs₃ hB hX hv hml hmar hKb Y hY).trans ?_
    rw [hc₁e]
    exact h₁ (by linarith) hs₁ hm1 hm (sum_nonneg fun _ _ => norm_nonneg _)
      ((t.sum_slope_le H exc ξ hB).trans hS) (by positivity) hcond
  · -- the errors of the base
    obtain ⟨N, hN, hN'⟩ := t.exists_gateList_steps H hV hV' ht.h₀_le hB hX s hs
    have h₃ : gprod (s ++ m) = gprod (N ++ m) := by rw [gprod_append, gprod_append, hN']
    rw [h₃, ginv_congr h₃]
    refine h₂ H t rfl hs₂ hB hv (((hN.append hml hmar).alongLines hV' hmar X).mono_const
        (Nat.cast_nonneg _) ?_)
    rw [mul_assoc _ κ₀]
    exact mul_le_mul_of_nonneg_left hKb (by positivity)

end

/-! ### Tools for the final statements -/

section
open MeshData SeamScales MeshRegular MeshLists MeshLocality

namespace MeshRegular

section Sizes
variable {L ρ₀ : ℕ} {G : Scales L ρ₀} [NeZero L]

/-- A disk has at most `m ^ 2` sites. -/
theorem card_disk_le_sq (A : MeshData G) (v : Vtx A.n) : #(A.dsk v).disk ≤ A.m ^ 2 := by
  have h₁ := A.sizes
  have h₂ : 100 * (A.dsk v).r ^ 2 = (10 * A.r) ^ 2 := by change 100 * A.r ^ 2 = _; ring
  exact ((A.dsk v).card_disk_le.trans h₂.le).trans (Nat.pow_le_pow_left (by omega) 2)

end Sizes

/-- Large cells turn the rate `c log s` into the rate `1`. -/
theorem exp_rate_le {c s : ℝ} (hs : 0 ≤ s) (hc : 1 ≤ c * Real.log s) :
    Real.exp (-(c * (s * Real.log s))) ≤ Real.exp (-s) := by
  refine Real.exp_le_exp.mpr (neg_le_neg ?_)
  calc s = 1 * s := (one_mul s).symm
    _ ≤ c * Real.log s * s := mul_le_mul_of_nonneg_right hc hs
    _ = _ := by ring

section Forms
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {t : SeamScales A} {b : ℝ}
  {H : Interaction L q ρ₀ b} {exc : Finset (Vtx A.n)} {ξ : ∀ v, Cfg (A.dsk v) q} {B : Finset (Site L) → Prop}
  [DecidablePred B] {X : Finset (Site L)} {N : List (Gate (Site L) q)} {ε : ℝ}

/-- **From the errors to the form in `OrderOnSpins.lean`**, for a part of the replaced amplitude. -/
theorem cutRegular_part (t : SeamScales A) (H : Interaction L q ρ₀ b) (exc : Finset (Vtx A.n))
    (ξ : ∀ v, Cfg (A.dsk v) q) (hB : ∀ Z, A.kop H exc ξ Z ≠ 0 → B Z → Z ⊆ X) {g : Gate (Site L) q}
    (hg : g.op = gprod N) (h : ∀ m ∈ [[], N],
      ‖ginv m * ((G.work H).fullE (t.seams exc ξ) G.tiltRule ((t.ops exc ξ H).keep B) - 1) * gprod m‖ ≤ ε) :
    CutRegular X g (partHam H exc ξ B) ε (t.part H exc ξ B) := by
  obtain ⟨h₁, h₂, h₃, -⟩ := t.part_regular H exc ξ hB
  refine ⟨1, _, _, one_ne_zero, Patchwork.fullZ_mem_unitary, h₂, h₃, by rw [one_smul]; exact h₁, ?_, ?_⟩
  · have h₄ : g.inv = ginv N :=
      calc g.inv = g.inv * (gprod N * ginv N) := by rw [gprod_mul_ginv, Matrix.mul_one]
        _ = g.inv * g.op * ginv N := by rw [hg, Matrix.mul_assoc]
        _ = ginv N := by rw [g.inv_op, Matrix.one_mul]
    rw [h₄, hg]
    exact h N (by simp)
  · have h₄ := h [] (by simp)
    rwa [ginv_nil, gprod_nil, Matrix.one_mul, Matrix.mul_one] at h₄

end Forms

end MeshRegular

end

/-! ### The opened disk -/

section
open MeshData SeamScales MeshRegular MeshLists MeshLocality

/-- **An opened disk is regular at its boundary**, Eq. (249) for the first cuts. The amplitude `t.M H v ξ` is
`U e^{-K/2} E` with a unitary `U` and an error `E`, both on the disk, for the Hamiltonian `K` of the opened
disk: the terms of the disk with `IsOuter`, minus the fields. The error is `e^{-c s log s}`, also after the
similarity by any gate `g` with the matrix `A.dg H v`, the ratio at the boundary of the disk. The openings and
the fields are arbitrary. The constants depend only on the range, on the ratio `M` of the lengths and on the
constant `Cs` for the seams. -/
theorem exists_cutRegular_opened (ρ₀ M Cs : ℕ) : ∃ C₀ c : ℝ, 1 ≤ C₀ ∧ 0 < c ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q ρ₀ b) {G : Scales L ρ₀} {A : MeshData G}
      (t : SeamScales A), G.M = M → C₀ * (1 + b) ≤ Real.log G.s → t.Tight Cs →
        Real.log A.m ≤ (G.s : ℝ) ^ (1 / 8 : ℝ) → ∀ (v : Vtx A.n) (ξ : Cfg (A.dsk v) q) {g : Gate (Site L) q},
          g.op = A.dg H v → CutRegular (A.dsk v).disk g ((A.dsk v).openedHam H ξ.σ ξ.P)
            (Real.exp (-(c * (G.s * Real.log G.s)))) (t.M H v ξ) := by
  obtain ⟨C₁, κ, hC₁, hκ, h₁⟩ := exists_gateList_boundary ρ₀ M Cs
  obtain ⟨C₂, c, hC₂, hc, h₂⟩ := exists_part_errors ρ₀ M Cs hκ
  refine ⟨C₁ + C₂, c, by linarith, hc, ?_⟩
  intro L q _ b H G A t hM hs ht hm v ξ g hg
  have hb := WeightedEvolution.strength_nonneg H
  have hs₁ : C₁ * (1 + b) ≤ Real.log G.s := (mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans hs
  have hs₂ : C₂ * (1 + b) ≤ Real.log G.s := (mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans hs
  have hv : v ∉ ({v}ᶜ : Finset (Vtx A.n)) := by simp
  set ξ' : ∀ v, Cfg (A.dsk v) q := Function.update default v ξ with hξ
  have e : ξ' v = ξ := Function.update_self _ _ _
  have hV : ∀ v' ∈ ({v} : Finset (Vtx A.n)), v' ∉ ({v}ᶜ : Finset (Vtx A.n)) := by simp
  have hV' : #({v} : Finset (Vtx A.n)) ≤ 2 := by simp
  have hB : ∀ Z, A.kop H {v}ᶜ ξ' Z ≠ 0 → (Z.Nonempty ∧ Z ⊆ (A.dsk v).disk) → Z ⊆ (A.dsk v).disk :=
    fun _ _ h => h.2
  have hX : ∀ v' ∉ ({v}ᶜ : Finset (Vtx A.n)), v' ∉ ({v} : Finset (Vtx A.n)) →
      Disjoint (A.dsk v).disk (A.dsk v').disk := fun v' h h' => absurd (by simpa using h) h'
  have h₃ := h₁ H t hM hs₁ ht.h₀_le (ξ := ξ') hV hV' v (mem_singleton_self v)
  have h₄ := cutRegular_part t H {v}ᶜ ξ' hB (N := A.boundaryList H v)
    (hg.trans (A.gprod_boundaryList H v).symm) (ε := Real.exp (-(c * (G.s * Real.log G.s)))) fun m hm' => by
      rcases List.mem_cons.mp hm' with rfl | hm'
      · exact h₂ H t hM hs₂ ht hm hV hV' hB hX (card_disk_le_sq A v) (GateList.nil t _ ξ' _) (Nat.zero_le _)
          (by positivity) _ (by simp)
      · obtain rfl := List.mem_singleton.mp hm'
        exact h₂ H t hM hs₂ ht hm hV hV' hB hX (card_disk_le_sq A v) h₃ (by gcongr; norm_num) le_rfl
          _ (by simp)
  rw [partHam_disk hv H ξ', e] at h₄
  exact h₄

/-- **The opened disks are regular**, in the form that the first pass needs. The gate is the gate `G.cutGate`
at the boundary of the disk, and the error is `e^{-s}`. The norms of the fields do not matter, so the
hypothesis on them is not used. The constant depends only on the range and on the constant `Cs` for the seams.
-/
theorem exists_openedRegular (ρ₀ q Cs a : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {L : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q ρ₀ b) {G : Scales L ρ₀}
      {A : MeshData G} (t : SeamScales A), t.h₀ ≤ Cs * G.s → G.s ^ 5 ≤ Cs * t.kw → G.M = 10000 →
      C * (1 + b) ≤ Real.log G.s →
        Real.log A.m ≤ (G.s : ℝ) ^ (1 / 8 : ℝ) → ∀ (v : Vtx A.n) (c : Cfg (A.dsk v) q),
          (∀ i, ‖c.P i‖ ≤ (A.m : ℝ) ^ a) →
            CutRegular (A.dsk v).disk (G.cutGate H (A.dcut v)) ((A.dsk v).openedHam H c.σ c.P)
              (Real.exp (-(G.s : ℝ))) (t.M H v c) := by
  obtain ⟨C₀, c, hC₀, hc, h⟩ := exists_cutRegular_opened ρ₀ 10000 Cs
  have h₀ : 0 ≤ 1 / c := by positivity
  refine ⟨C₀ + 1 / c, by linarith, ?_⟩
  intro L _ b H G A t hh hk hM hs hm v ξ _
  have hb := WeightedEvolution.strength_nonneg H
  have hs₁ : C₀ * (1 + b) ≤ Real.log G.s := (mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans hs
  have hs₂ : 1 / c ≤ Real.log G.s := (le_mul_of_one_le_right h₀ (by linarith)).trans
    ((mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans hs)
  exact (h H t hM hs₁ ⟨hh, hk⟩ hm v ξ rfl).mono
    (exp_rate_le (Nat.cast_nonneg _) (by rwa [div_le_iff₀' hc] at hs₂))

end

end GibbsDepth
