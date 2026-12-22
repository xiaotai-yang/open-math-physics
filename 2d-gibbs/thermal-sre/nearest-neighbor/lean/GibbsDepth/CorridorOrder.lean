import GibbsDepth.CorridorOrderAux
import GibbsDepth.MeshRegular
import GibbsDepth.MeshScales

/-!
# The relative order at the corridors of the mesh (Section 16.4)

The second pass of the assembly cuts the replaced amplitude along the two cut lines of every edge `e` between
two opened disks. For one corridor this file proves Eq. (222): a positive combination of products of operators
on the two sides agrees with the outside weight of the corridor in relative order, up to the error `m⁻ᵃ` for
any exponent `a`. Here `m` is the pitch of the mesh.

**The setting** is that of `MeshAmplitude.lean`. The inside of the cut is `N = A.corr e` with the amplitude
`t.cRin H exc ξ e` and the Hamiltonian `K = (corridorHam h₁ h₂ H ξ).K`. The gate at the cut is
`t.ecutGate H exc ξ e`, with the matrix `t.cg H exc ξ e`. The free region `Y` consists of the inner chambers
`A.innerCorr e (n / 8)`, where `n = A.numCh`. So the pressure corrections act on the terminals
`A.terminals e (n / 8)`.

**The proof** is `order_corridor` in `OrderOnSpins.lean`. Its hypotheses are:
* `QuietCut` and the estimate (q1): `CorridorOrder.quietCut` and `CorridorOrder.quiet_withFields`. By
  `LineGates.corridor_quiet` the similarity by the gate hardly moves evolutions that start in the inner
  chambers, for starts of any size. A term that meets the inner chambers leaves them by at most one chamber.
  `CorridorOrder.exists_quiet` has the constants: the time is `s ^ (1 / 4)`, the cost of the gate is
  `O((1 + b) m)`, and the errors are `e⁻ˢ`.
* The comparison of pressures: `CorridorOrder.exists_comparison`, from `exists_corridor_comparison`.
* The separate fields act on two arms: `CorridorOrder.onTwoArms_gates`.
* The regularity of the amplitude: `exists_cutRegular_corridor` in `MeshRegular.lean`.

**Results.** The conditions on the lengths are `SeamScales.OrderScales t C₀ b Cs`: `t.Tight Cs`,
`log s ≥ C₀ (1 + b)`, and `w`, `log m ≤ s ^ (1 / 8)`. The norms of the fields are at most `m ^ p₀`, where the
exponent `p₀` is arbitrary.
* `exists_order_corridor`: the relative order. There are no hypotheses on the amplitude.
* `exists_order_corridor_band`: the same with natural exponents and with the bands `A.band e` as the zone of
  the cut, for any gate with the matrix `t.cg H exc ξ e`. With the combination as the reference `S e` this is
  the field `separable` of `CorridorPass`. The fields `order_le` and `le_order` follow with `CutFamily.order`
  or `RelOrder.comp`.
* `exists_orderScales`: the lengths of `MeshScales.lean` satisfy the conditions.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace GibbsDepth
open Assembly OrientedBase Schedule

/-! ### Quiet evolutions in a corridor -/

namespace CorridorOrder
open RingData DiskData RingGeometry MeshData MeshAmplitude MeshLocality CorridorHam SeamScales

section Quiet
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {t : SeamScales A} {b : ℝ}
  {H : Interaction L q ρ₀ b} {exc : Finset (Vtx A.n)} {ξ : ∀ v, Cfg (A.dsk v) q} {e : Edg A.n}
  {J : Type*} [Fintype J] {F : J → Finset (Site L)} {κ k₀ k₁ a Cs : ℕ} {κ₀ τ : ℝ} {X : Op (Site L) q}

/-- The Hamiltonian of a corridor is the sum of the operators of the atoms in the corridor. -/
theorem sum_ops_corr (t : SeamScales A) (H : Interaction L q ρ₀ b) (ξ : ∀ v, Cfg (A.dsk v) q)
    (h₁ : e.1 ∉ exc) (h₂ : tip e ∉ exc) :
    ∑ Z with Z.Nonempty ∧ Z ⊆ A.corr e, t.ops exc ξ H Z = (corridorHam h₁ h₂ H ξ).K := by
  rw [corridorHam_K, ← keep_K_eq t H exc ξ, keep_K]
  refine (sum_subset (filter_subset_filter _ (subset_univ _)) fun Z hZ hZ' => ?_).symm
  by_contra hne
  exact hZ' (mem_filter.mpr ⟨mem_atoms_of_ne hne, (mem_filter.mp hZ).2⟩)

/-- **Quiet evolutions of operators on the inner chambers**, of any size. The similarity by the gate at the
corridor hardly changes the evolution under the Hamiltonian of the corridor. -/
theorem quiet_of_inner (h : t.LineGates exc ξ ∅ (A.cutLines e) F (t.ecutGates H exc ξ e) κ k₀ k₁ a Cs κ₀ b)
    (h₁ : e.1 ∉ exc) (h₂ : tip e ∉ exc) (hv : Real.log (#(A.corr e) + 2) ≤ G.s)
    (hX : SupportedOn (A.innerCorr e (A.numCh / 8 - 1)) X) (hτ : |τ| ≤ (G.s : ℝ) ^ (1 / 3 : ℝ)) :
    ‖(t.ecutGate H exc ξ e).inv * evo (corridorHam h₁ h₂ H ξ).K τ X * (t.ecutGate H exc ξ e).op -
      evo (corridorHam h₁ h₂ H ξ).K τ X‖ ≤ 2 * ‖X‖ * Real.exp (-(lineRate ρ₀ * G.s * Real.log G.s)) := by
  have key := h.corridor_quiet (σ := (t.seams exc ξ).full) (k := t.ops exc ξ H)
    (I := {Z | Z.Nonempty ∧ Z ⊆ A.corr e}) (fun _ => rfl) (fun _ _ _ => rfl)
    (fun Z hZ _ => (mem_filter.mp hZ).2.2) hv Subset.rfl hX
    (fun g hg => (disjoint_lineZone_inner t ξ e).mono_left (supp_of_mem_ecutGates h₁ h₂ hg)) hτ
  rwa [sum_ops_corr t H ξ h₁ h₂, (t.gprod_ecutGates H exc ξ e).1, (t.gprod_ecutGates H exc ξ e).2] at key

/-- **The single terms of a corridor.** The terms that meet the inner chambers leave them by at most one
chamber, and the fields do not leave them. -/
theorem Sp_subset_innerCorr (h₁ : e.1 ∉ exc) (h₂ : tip e ∉ exc)
    {i : Finset (Site L) ⊕ (A.dsk e.1).Arc ⊕ (A.dsk (tip e)).Arc} (hi : i ∈ (corridorHam h₁ h₂ H ξ).idx)
    (hY : ¬ Disjoint ((corridorHam h₁ h₂ H ξ).Sp i) (A.innerCorr e (A.numCh / 8))) :
    (corridorHam h₁ h₂ H ξ).Sp i ⊆ A.innerCorr e (A.numCh / 8 - 1) := by
  have hsub := Sp_subset hi
  rcases i with Z | i | i
  · exact subset_innerCorr_of_meets (H.range Z (inl_mem_idx.mp hi).2) hsub hY
  · exact (fld_subset_innerCorr_of_meets hsub hY).trans (innerCorr_mono (Nat.sub_le _ _))
  · exact (fld_subset_innerCorr_of_meets hsub hY).trans (innerCorr_mono (Nat.sub_le _ _))

end Quiet

section QuietCuts
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {t : SeamScales A} {b : ℝ}
  {H : Interaction L q ρ₀ b} {exc : Finset (Vtx A.n)} {ξ : ∀ v, Cfg (A.dsk v) q} {e : Edg A.n}
  {J : Type*} [Fintype J] {F : J → Finset (Site L)} {κ k₀ k₁ a Cs : ℕ} {κ₀ : ℝ}

/-- The outer chambers are the complement of the inner ones. -/
theorem corr_sdiff_innerCorr (A : MeshData G) (e : Edg A.n) (k : ℕ) :
    A.corr e \ A.innerCorr e k = A.terminals e k := by
  ext x
  rw [mem_sdiff, mem_innerCorr, mem_terminals]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨h₁, ?_⟩
    by_contra h
    exact h₂ ⟨h₁, by omega, by omega⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨h₁, fun h => by omega⟩

/-- The total norm of the terms of a corridor. -/
theorem sum_norm_le (h₁ : e.1 ∉ exc) (h₂ : tip e ∉ exc) (H : Interaction L q ρ₀ b) {cap : ℝ}
    (hcap : ∀ v ∉ exc, ∀ i, ‖(ξ v).P i‖ ≤ cap) :
    ∑ i ∈ (corridorHam h₁ h₂ H ξ).idx, ‖(corridorHam h₁ h₂ H ξ).op i‖ ≤ A.r * A.m * b + 8 * A.r * cap :=
  sum_norm_op_le _ (fun h => absurd (mem_filter.mp h).2.1.1 not_nonempty_empty) (hcap _ h₁) (hcap _ h₂)

/-- **The hypotheses of Proposition 9 at a corridor.** The inside is the corridor, and the gate does not act
on the inner chambers. A unitary on the inner chambers changes only the terms that meet them. The similarity
by the gate hardly moves the evolution of these changes. The time can be at most `s ^ (1 / 3)`, and `Λ` is
the cost of the gate. -/
theorem quietCut
    (h : t.LineGates exc ξ ∅ (A.cutLines e) F (t.ecutGates H exc ξ e) κ k₀ k₁ a Cs κ₀ b)
    (h₁ : e.1 ∉ exc) (h₂ : tip e ∉ exc) (hv : Real.log (#(A.corr e) + 2) ≤ G.s) {Λ T ε₀ : ℝ}
    (hΛ : (t.ecutGate H exc ξ e).CostLE Λ) (hT : 1 ≤ T) (hT' : T ≤ (G.s : ℝ) ^ (1 / 3 : ℝ))
    (htail : 4 * Λ ≤ Real.cosh T) (hsmall : ε₀ * T ≤ 1 / 2)
    (hε : 4 * (∑ i ∈ (corridorHam h₁ h₂ H ξ).idx, ‖(corridorHam h₁ h₂ H ξ).op i‖) *
      Real.exp (-(lineRate ρ₀ * G.s * Real.log G.s)) ≤ ε₀) :
    QuietCut (A.corr e) (A.innerCorr e (A.numCh / 8)) (t.ecutGate H exc ξ e) (corridorHam h₁ h₂ H ξ).K
      Λ ε₀ T where
  subset := innerCorr_subset e _
  away := ((disjoint_lineZone_inner t ξ e).mono_left (supp_ecutGate h₁ h₂)).mono_right
    (innerCorr_mono (by omega))
  herm := K_isHermitian _
  supp := supportedOn_K _
  cost := hΛ
  time := hT
  tail := htail
  small := hsmall
  quiet := by
    refine QuietCut.quiet_of_local (K_eq_sum _) (fun i _ => supportedOn_op _ i)
      (ε := fun i => 4 * Real.exp (-(lineRate ρ₀ * G.s * Real.log G.s)) *
        ‖(corridorHam h₁ h₂ H ξ).op i‖) ?_ ?_
    · rw [← mul_sum]
      refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun _ _ _ => norm_nonneg _) (by positivity)) ((le_of_eq ?_).trans hε)
      ring
    · intro i hi hY X hX hXn τ hτ
      refine (quiet_of_inner h h₁ h₂ hv (hX.mono (Sp_subset_innerCorr h₁ h₂ hi hY)) (hτ.trans hT')).trans ?_
      calc 2 * ‖X‖ * Real.exp (-(lineRate ρ₀ * G.s * Real.log G.s)) ≤
            2 * (2 * ‖(corridorHam h₁ h₂ H ξ).op i‖) * Real.exp (-(lineRate ρ₀ * G.s * Real.log G.s)) := by
              gcongr
        _ = _ := by ring

/-- **The estimate (q1) at a corridor.** The change from the Hamiltonian of the corridor to a Hamiltonian
with separate fields acts in the middle of the corridor. So the similarity by the gate hardly moves its
evolution. -/
theorem quiet_withFields
    (h : t.LineGates exc ξ ∅ (A.cutLines e) F (t.ecutGates H exc ξ e) κ k₀ k₁ a Cs κ₀ b)
    (h₁ : e.1 ∉ exc) (h₂ : tip e ∉ exc) (hv : Real.log (#(A.corr e) + 2) ≤ G.s) {cap : ℝ}
    (θ : A.SepFields e q cap) {τ : ℝ} (hτ : |τ| ≤ (G.s : ℝ) ^ (1 / 3 : ℝ)) :
    ‖(t.ecutGate H exc ξ e).inv * evo (corridorHam h₁ h₂ H ξ).K τ
        ((corridorHam h₁ h₂ H ξ).withFields θ - (corridorHam h₁ h₂ H ξ).K) * (t.ecutGate H exc ξ e).op -
      evo (corridorHam h₁ h₂ H ξ).K τ ((corridorHam h₁ h₂ H ξ).withFields θ - (corridorHam h₁ h₂ H ξ).K)‖ ≤
      2 * (∑ i ∈ (corridorHam h₁ h₂ H ξ).idx, ‖(corridorHam h₁ h₂ H ξ).op i‖ + 2 * cap) *
        Real.exp (-(lineRate ρ₀ * G.s * Real.log G.s)) := by
  refine (quiet_of_inner h h₁ h₂ hv ((supportedOn_withFields_sub_K _ θ).mono
    ((A.middle_subset_innerCorr e).trans (innerCorr_mono (Nat.sub_le _ _)))) hτ).trans ?_
  have := norm_withFields_sub_K_le (corridorHam h₁ h₂ H ξ) θ
  gcongr

/-- The Hamiltonians with separate fields act on two arms, for the gates at the two cut lines. -/
theorem onTwoArms_gates (h₁ : e.1 ∉ exc) (h₂ : tip e ∉ exc) {cap : ℝ} (θ : A.SepFields e q cap) :
    OnTwoArms (A.corr e) (t.lcutGate H exc ξ e 4).supp (t.lcutGate H exc ξ e 1).supp
      ((corridorHam h₁ h₂ H ξ).withFields θ) := by
  refine onTwoArms_swap _ θ (Nat.mul_div_le A.numCh 8) Subset.rfl (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨h₃, h₄⟩ := mem_inter.mp hx
    exact ⟨h₄, (chamber_of_mem_lineZone h₄).2 (supp_lcutGate h₁ h₂ 4 h₃)⟩
  · obtain ⟨h₃, h₄⟩ := mem_inter.mp hx
    exact ⟨h₄, (chamber_of_mem_lineZone h₄).1 (supp_lcutGate h₁ h₂ 1 h₃)⟩

end QuietCuts

end CorridorOrder

/-! ### The comparison of pressures at a corridor -/

/-- **The conditions on the lengths** for the relative order at the corridors. The end blocks of the lines
have height `O(s)`, and there are at least about `s⁵` walls. The cells are large, `log s ≥ C₀ (1 + b)`. The
radius `w` of the openings and the logarithm of the pitch `m` are at most `s ^ (1 / 8)`. The lengths of
`MeshScales.lean` satisfy these conditions, see `exists_orderScales`. -/
structure SeamScales.OrderScales {L ρ₀ : ℕ} {G : Scales L ρ₀} {A : MeshData G} (t : SeamScales A) (C₀ b : ℝ)
    (Cs : ℕ) : Prop where
  tight : t.Tight Cs
  cells : C₀ * (1 + b) ≤ Real.log G.s
  width : (A.w : ℝ) ≤ (G.s : ℝ) ^ (1 / 8 : ℝ)
  pitch : Real.log A.m ≤ (G.s : ℝ) ^ (1 / 8 : ℝ)

namespace CorridorOrder

/-- The size of the cells, the distance of the marks and the radius of the rings. -/
theorem s_le_m {L ρ₀ : ℕ} {G : Scales L ρ₀} (A : MeshData G) : G.s ≤ A.m ∧ G.s ≤ A.u ∧ A.r ≤ A.m := by
  have h₀ := A.toDiskLengths.scales
  have h₀' := A.sizes
  have hs1 := G.s_le_side 0
  omega

end CorridorOrder

namespace SeamScales
open RingData DiskData RingGeometry MeshData MeshAmplitude MeshLocality CorridorHam CorridorOrder

section Scales
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} {A : MeshData G} {t : SeamScales A} {C₀ C₁ b : ℝ} {Cs : ℕ}

theorem OrderScales.mono (h : t.OrderScales C₀ b Cs) (hb : 0 ≤ b) (hC : C₁ ≤ C₀) : t.OrderScales C₁ b Cs :=
  { h with cells := (mul_le_mul_of_nonneg_right hC (by linarith)).trans h.cells }

/-- The sizes in the form of `CorridorOrder.Sizes`. -/
theorem OrderScales.sizes (h : t.OrderScales C₀ b Cs) (hb : 0 ≤ b) (h₁ : 128 ≤ C₀) : Sizes C₀ b G.s A.m :=
  ⟨hb, G.s_pos, (s_le_m A).1, h₁, h.cells, h.pitch⟩

/-- There are many chambers. -/
theorem OrderScales.pow_le_numCh [NeZero L] (h : t.OrderScales C₀ b Cs) (hCs : (Cs : ℝ) ≤ G.s) :
    G.s ^ 4 ≤ A.numCh := by
  have k₂ := h.tight.le_kw
  have k₃ := kw_le_chambers t
  have hCs : Cs ≤ G.s := by exact_mod_cast hCs
  have k₄ : G.s ^ 4 * G.s ≤ t.kw * G.s := by
    calc G.s ^ 4 * G.s = G.s ^ 5 := by ring
      _ ≤ Cs * t.kw := k₂
      _ ≤ G.s * t.kw := Nat.mul_le_mul_right _ hCs
      _ = _ := Nat.mul_comm _ _
  have k₅ := Nat.le_of_mul_le_mul_right k₄ G.s_pos
  omega

end Scales

end SeamScales

namespace CorridorOrder
open RingData DiskData RingGeometry MeshData MeshAmplitude MeshLocality CorridorHam SeamScales

/-- **The comparison of pressures at the corridors of a replaced amplitude**, Eq. (398). If the norms of the
fields are at most `m ^ p₀`, the comparison passes from the Hamiltonians with separate fields to the
Hamiltonian of the corridor. The loss is `m ^ (-(p₀ + 4) (a + 1))`, for any `a`. The operators act on the
outer eighths of the chambers and have norms at most `m ^ (p₀ + 4)`. The parameter `d` of
`exists_corridor_comparison` is `s ^ (1 / 30)`. -/
theorem exists_comparison (ρ₀ q : ℕ) [NeZero q] {a p₀ : ℝ} (ha : 0 ≤ a) (hp₀ : 0 ≤ p₀) (Cs : ℕ) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ {L : ℕ} [NeZero L] {b : ℝ} {G : Scales L ρ₀} {A : MeshData G} {t : SeamScales A}
      (H : Interaction L q ρ₀ b) {exc : Finset (Vtx A.n)} (ξ : ∀ v, Cfg (A.dsk v) q) {e : Edg A.n}
      (h₁ : e.1 ∉ exc) (h₂ : tip e ∉ exc), t.OrderScales C₀ b Cs →
        (∀ v ∉ exc, ∀ i, ‖(ξ v).P i‖ ≤ (A.m : ℝ) ^ p₀) →
        PressureComparison (A.terminals e (A.numCh / 8)) (corridorHam h₁ h₂ H ξ).K
          ((corridorHam h₁ h₂ H ξ).withFields (cap := ((A.m : ℝ) ^ (p₀ + 4)) ^ (2 * (a + 1) + 40)))
          ((A.m : ℝ) ^ (p₀ + 4)) (((A.m : ℝ) ^ (p₀ + 4)) ^ (-(a + 1))) := by
  obtain ⟨C₁, hC₁, hcomp⟩ := exists_corridor_comparison q ρ₀ (a := a + 1) (by linarith)
  obtain ⟨A₁, hA₁, g₁⟩ := exists_pow_le_exp 1 30
  have hQ : 0 ≤ |Real.log q| := abs_nonneg _
  have hCs : (0 : ℝ) ≤ Cs := Nat.cast_nonneg _
  have hρ : (0 : ℝ) ≤ ρ₀ := Nat.cast_nonneg _
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, C₀ = 30 * A₁ + 30 * C₁ + 120 * (p₀ + 4) + 9 * (ρ₀ + 1) + |Real.log q| + 128 + Cs :=
    ⟨_, rfl⟩
  have c₁ : 30 * A₁ ≤ C₀ := by linarith
  have c₂ : 30 * C₁ ≤ C₀ := by linarith
  have c₃ : 120 * (p₀ + 4) ≤ C₀ := by linarith
  have c₄ : 9 * ((ρ₀ : ℝ) + 1) ≤ C₀ := by linarith
  have c₅ : |Real.log q| ≤ C₀ := by linarith
  have c₆ : 128 ≤ C₀ := by linarith
  have c₇ : (Cs : ℝ) ≤ C₀ := by linarith
  clear hC₀
  refine ⟨C₀, by linarith, ?_⟩
  intro L _ b G A t H exc ξ e h₁ h₂ hsc hcap
  have hb := WeightedEvolution.strength_nonneg H
  obtain ⟨-, hsu, hrm⟩ := s_le_m A
  have S := hsc.sizes hb c₆
  obtain ⟨hs0, hm0, hsm', hCx, hy, hxs, hm, hX1⟩ := S.basic
  have hrm' : (A.r : ℝ) ≤ A.m := by exact_mod_cast hrm
  have hcard : (#(A.corr e) : ℝ) ≤ A.m * A.m := by
    exact_mod_cast (CorridorChambers.card_corr_le A e).trans (Nat.mul_le_mul_right _ hrm)
  have hcube := (S.cube (t := p₀ + 4) (by linarith)).2.1
  have hn : (G.s : ℝ) ^ 4 ≤ A.numCh := by exact_mod_cast hsc.pow_le_numCh (c₇.trans (hCx.trans hxs))
  have hu : (G.s : ℝ) ≤ A.u := by exact_mod_cast hsu
  -- the parameter `d`
  set x := Real.log G.s with hx
  have hes : Real.exp x = G.s := Real.exp_log hs0
  set d := Real.exp (x / 30) with hd
  have dpow : ∀ k : ℕ, d ^ k = Real.exp (k * x / 30) := fun k => by
    rw [hd, ← Real.exp_nat_mul]; congr 1; ring
  have h8 : (G.s : ℝ) ^ (1 / 8 : ℝ) = Real.exp (x / 8) := by rw [rpow_eq_exp hs0]; congr 1; ring
  have hw : (A.w : ℝ) ≤ d ^ 4 := by
    refine hsc.width.trans ?_
    rw [h8, dpow]
    exact Real.exp_le_exp.mpr (by push_cast; linarith)
  have hlogM : Real.log ((A.m : ℝ) ^ (p₀ + 4)) ≤ d ^ 4 := by
    have e₁ : d ^ 4 = Real.exp (x / 120) * Real.exp (x / 8) := by
      rw [dpow, ← Real.exp_add]; congr 1; push_cast; ring
    rw [Real.log_rpow hm0, e₁, ← h8]
    exact mul_le_mul (by linarith [Real.add_one_le_exp (x / 120)]) hsc.pitch (Real.log_natCast_nonneg _)
      (Real.exp_pos _).le
  refine hcomp (corridorHam h₁ h₂ H ξ) (d := d) (by linarith [Real.add_one_le_exp (x / 30)]) ?_ hw ?_ ?_
    hlogM ?_ ?_ ?_ (Nat.mul_div_le _ _)
  · have := g₁ (x / 30) (by linarith)
    rw [pow_one] at this
    linarith
  · refine le_trans ?_ hu
    have e₁ : (G.s : ℝ) = Real.exp (x / 3) * d ^ 20 := by
      rw [dpow, ← Real.exp_add, ← hes]; congr 1; push_cast; ring
    calc 3 * d ^ 20 * (ρ₀ + 1) = 3 * (ρ₀ + 1) * d ^ 20 := by ring
      _ ≤ Real.exp (x / 3) * d ^ 20 := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (x / 3)])
          (by positivity)
      _ = G.s := e₁.symm
  · refine le_trans ?_ hcube
    have : (128 : ℝ) ≤ A.m := c₆.trans hm
    nlinarith
  · refine le_trans ?_ hn
    have h₃ : 0 ≤ C₁ * d ^ 32 := by positivity
    have e₁ : (G.s : ℝ) ^ 4 = Real.exp (14 * x / 5) * d ^ 36 := by
      rw [dpow, ← Real.exp_add, ← hes, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    calc C₁ * d ^ 32 * Real.log ((A.m : ℝ) ^ (p₀ + 4)) ≤ C₁ * d ^ 32 * d ^ 4 :=
          mul_le_mul_of_nonneg_left hlogM h₃
      _ = C₁ * d ^ 36 := by ring
      _ ≤ Real.exp (14 * x / 5) * d ^ 36 := mul_le_mul_of_nonneg_right
          (by linarith [Real.add_one_le_exp (14 * x / 5)]) (by positivity)
      _ = (G.s : ℝ) ^ 4 := e₁.symm
  · refine le_trans ?_ hcube
    calc (#(A.corr e) : ℝ) * Real.log q ≤ #(A.corr e) * |Real.log q| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)
      _ ≤ A.m * A.m * A.m := mul_le_mul hcard (c₅.trans hm) hQ (by positivity)
  · refine (sum_norm_le h₁ h₂ H hcap).trans (le_trans ?_ (S.norms_le hp₀))
    gcongr

/-! ### Proposition 9 at the corridors -/

section Corridor
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {t : SeamScales A} {b : ℝ}
  {H : Interaction L q ρ₀ b} {exc : Finset (Vtx A.n)} {ξ : ∀ v, Cfg (A.dsk v) q} {e : Edg A.n}

/-- **The gates at a corridor as gates along its two cut lines.** A list of gates near the two disks at the
edge can contain closed curves of gates, which would run through the corridor. The gates at the corridor act
only near the two cut lines and in their end regions. -/
theorem lineGates_cutLines {Cs R : ℕ} {K κ₀ : ℝ}
    (h : t.GateList exc ξ {e.1, tip e} (t.ecutGates H exc ξ e) R K) (h₁ : e.1 ∉ exc) (h₂ : tip e ∉ exc)
    (ht : t.Tight Cs) (hκ₀ : 0 ≤ κ₀) (hR : R ≤ margin G) (hK : K ≤ κ₀ * (1 + b))
    (hs : cellConst ρ₀ (1600 * G.M ^ 2) 2 48 (40000 * G.M ^ 2) Cs κ₀ * (1 + b) ≤ Real.log G.s) :
    t.LineGates exc ξ ∅ (A.cutLines e) (t.ends ξ {e.1, tip e}) (t.ecutGates H exc ξ e) (1600 * G.M ^ 2) 2 48
      (40000 * G.M ^ 2) Cs κ₀ b where
  tight := ht
  cells := hs
  curves i hi := absurd hi (notMem_empty i)
  lines := card_le_two
  ends := t.card_ends_le ξ card_le_two
  slope := hκ₀
  gates := ⟨margin G, R, K, tameList_cutLines h.tame h₁ h₂ fun v _ l hl => t.lineEnd_subset_ends ξ (by
    rcases mem_insert.mp hl with h | h
    exacts [(Prod.ext_iff.mp h).1, (Prod.ext_iff.mp (mem_singleton.mp h)).1]), hR, hR, hK⟩

end Corridor

/-- **The hypotheses of Proposition 9 at the corridors of a replaced amplitude.** The time is
`T = s ^ (1 / 4)`, the cost of the gate is `Λ = 3 κ (1 + b) m`, and the errors for the evolutions are `e⁻ˢ`.
The second estimate is (q1) for the Hamiltonians with separate fields, and the third one bounds the total
error in `order_corridor`. The constant `κ` depends only on `ρ₀`, `M` and `Cs`. -/
theorem exists_quiet (ρ₀ M Cs : ℕ) : ∃ κ : ℝ, 0 ≤ κ ∧ ∀ {a p₀ : ℝ}, 0 ≤ a → 0 ≤ p₀ → ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} {G : Scales L ρ₀}, G.M = M → ∀ {A : MeshData G} {t : SeamScales A}
      (H : Interaction L q ρ₀ b) {exc : Finset (Vtx A.n)} (ξ : ∀ v, Cfg (A.dsk v) q) {e : Edg A.n}
      (h₁ : e.1 ∉ exc) (h₂ : tip e ∉ exc), t.OrderScales C₀ b Cs →
        (∀ v ∉ exc, ∀ i, ‖(ξ v).P i‖ ≤ (A.m : ℝ) ^ p₀) →
        QuietCut (A.corr e) (A.innerCorr e (A.numCh / 8)) (t.ecutGate H exc ξ e) (corridorHam h₁ h₂ H ξ).K
          (3 * (κ * (1 + b)) * A.m) (Real.exp (-(G.s : ℝ))) ((G.s : ℝ) ^ (1 / 4 : ℝ)) ∧
        (∀ (θ : A.SepFields e q (((A.m : ℝ) ^ (p₀ + 4)) ^ (2 * (a + 1) + 40))) (τ : ℝ),
          |τ| ≤ (G.s : ℝ) ^ (1 / 4 : ℝ) → ‖(t.ecutGate H exc ξ e).inv * evo (corridorHam h₁ h₂ H ξ).K τ
            ((corridorHam h₁ h₂ H ξ).withFields θ - (corridorHam h₁ h₂ H ξ).K) * (t.ecutGate H exc ξ e).op -
              evo (corridorHam h₁ h₂ H ξ).K τ ((corridorHam h₁ h₂ H ξ).withFields θ -
                (corridorHam h₁ h₂ H ξ).K)‖ ≤ Real.exp (-(G.s : ℝ))) ∧
        (∀ ε ≤ (A.m : ℝ) ^ (-(a + 1)), cutOrderErr (((A.m : ℝ) ^ (p₀ + 4)) ^ (-(a + 1))) ε
          (Real.exp (-(G.s : ℝ))) (3 * (κ * (1 + b)) * A.m) ((G.s : ℝ) ^ (1 / 4 : ℝ)) ≤ (A.m : ℝ) ^ (-a)) ∧
        2 * (3 * (κ * (1 + b)) * A.m) ≤ (A.m : ℝ) ^ (p₀ + 4) ∧ (A.m : ℝ) ^ (-a) ≤ 1 := by
  obtain ⟨C₁, κ, hC₁, hκ, g₁⟩ := exists_gateList_corridor ρ₀ M Cs
  refine ⟨κ, hκ, fun {a p₀} ha hp₀ => ?_⟩
  have hr := lineRate_pos ρ₀
  have hB := slopeBound_pos
  have hcell := one_le_cellConst ρ₀ (1600 * M ^ 2) 2 48 (40000 * M ^ 2) Cs hκ
  have hrr : 0 ≤ 3 / lineRate ρ₀ := by positivity
  obtain ⟨P, hP⟩ : ∃ P, P = (p₀ + 4) * (2 * (a + 1) + 40) := ⟨_, rfl⟩
  have hP4 : p₀ + 4 ≤ P := by rw [hP]; exact le_mul_of_one_le_right (by linarith) (by linarith)
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, C₀ = C₁ + P + 24 * κ + 3 / lineRate ρ₀ + (a + 4) +
    210 * (2 + 7 * slopeBound) + 128 + cellConst ρ₀ (1600 * M ^ 2) 2 48 (40000 * M ^ 2) Cs κ := ⟨_, rfl⟩
  have c₁ : C₁ ≤ C₀ := by linarith
  have c₂ : P ≤ C₀ := by linarith
  have c₃ : 24 * κ ≤ C₀ := by linarith
  have c₄ : 3 / lineRate ρ₀ ≤ C₀ := by linarith
  have c₅ : a + 4 ≤ C₀ := by linarith
  have c₆ : 210 * (2 + 7 * slopeBound) ≤ C₀ := by linarith
  have c₇ : 128 ≤ C₀ := by linarith
  have c₈ : cellConst ρ₀ (1600 * M ^ 2) 2 48 (40000 * M ^ 2) Cs κ ≤ C₀ := by linarith
  clear hC₀
  refine ⟨C₀, by linarith, ?_⟩
  intro L q _ b G hM A t H exc ξ e h₁ h₂ hsc hcap
  subst hM
  have hb := WeightedEvolution.strength_nonneg H
  have S := hsc.sizes hb c₇
  obtain ⟨hs0, hm0, hsm', hCx, hy, hxs, hm, hX1⟩ := S.basic
  have hrm := (s_le_m A).2.2
  have hrm' : (A.r : ℝ) ≤ A.m := by exact_mod_cast hrm
  have hnorm : ∑ i ∈ (corridorHam h₁ h₂ H ξ).idx, ‖(corridorHam h₁ h₂ H ξ).op i‖ ≤ (A.m : ℝ) ^ (p₀ + 4) := by
    refine (sum_norm_le h₁ h₂ H hcap).trans (le_trans ?_ (S.norms_le hp₀))
    gcongr
  -- the gates
  have hlist : t.GateList exc ξ {e.1, tip e} (t.ecutGates H exc ξ e) _ _ :=
    (g₁ H t (ξ := ξ) rfl (hsc.mono hb c₁).cells hsc.tight.h₀_le h₁ h₂).1
  have hgates := lineGates_cutLines hlist h₁ h₂ hsc.tight hκ (by rw [margin]; gcongr; norm_num) le_rfl
    (hsc.mono hb c₈).cells
  have hcost := ecutGate_costLE hlist.tame h₁ h₂
  obtain ⟨T₁, T₂, T₃, T₄⟩ := S.time hκ c₃
  have hv := S.log_card_le ((CorridorChambers.card_corr_le A e).trans (Nat.mul_le_mul_right _ hrm))
  have hM₀ : 0 < (A.m : ℝ) ^ (p₀ + 4) := Real.rpow_pos_of_pos hm0 _
  refine ⟨quietCut hgates h₁ h₂ hv hcost T₁ T₂ T₃ T₄ (S.error_le (hP4.trans c₂) (by linarith) hr c₄),
    fun θ τ hτ => (quiet_withFields hgates h₁ h₂ hv θ (hτ.trans T₂)).trans (S.error_le c₂ ?_ hr c₄),
    fun ε hε => S.order_le ha hp₀ hκ c₃ c₅ c₆ hε, ?_, ?_⟩
  · have k₂ : ((A.m : ℝ) ^ (p₀ + 4)) ^ (2 * (a + 1) + 40) = (A.m : ℝ) ^ P := by
      rw [← Real.rpow_mul hm0.le, hP]
    have k₃ : (A.m : ℝ) ^ (p₀ + 4) ≤ (A.m : ℝ) ^ P := S.mono hP4
    rw [k₂]
    linarith
  · have h₃ := S.cost_le hκ c₃
    have h₄ := (S.cube (t := p₀ + 4) (by linarith)).2.1
    linarith [h₃.1, h₃.2]
  · have := S.mono (t := -a) (t' := 0) (by linarith)
    rwa [Real.rpow_zero] at this

end CorridorOrder

/-! ### The relative order at a corridor -/

open RingData DiskData RingGeometry MeshData MeshAmplitude MeshLocality CorridorHam CorridorOrder
  SeamScales in
/-- **The relative order at the corridors of a replaced amplitude**, Section 16.4 and Eq. (222) for the
second cuts. Let the edge `e` have no end in `exc`. The inside of the cut is the corridor `A.corr e` with the
amplitude `t.cRin H exc ξ e`, and `t.ecutGate H exc ξ e` is the gate `t.cg H exc ξ e` at the two cut lines. A
positive combination of products `P₁ P₂` agrees with the outside weight of the corridor up to the relative
error `m⁻ᵃ`. The factors are positive semidefinite. They act on the outside sites of the zone `Zn` of the cut
in the square `side1 e` and in the square `side2 e`. With this combination as the reference `S e`, the field
`separable` of `CorridorPass` holds.

The exponent `a` of the accuracy and the exponent `p₀` for the norms of the fields are arbitrary. The
constant `C₀` depends on them, on the range `ρ₀`, on the dimension `q` of a spin, on the ratio `M` of the
lengths, and on the constant `Cs` for the seams. -/
theorem exists_order_corridor (ρ₀ M q : ℕ) [NeZero q] {a p₀ : ℝ} (ha : 0 ≤ a) (hp₀ : 0 ≤ p₀) (Cs : ℕ) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ {L : ℕ} [NeZero L] {b : ℝ} {G : Scales L ρ₀}, G.M = M → ∀ {A : MeshData G} {t : SeamScales A}
      (H : Interaction L q ρ₀ b) {exc : Finset (Vtx A.n)} (ξ : ∀ v, Cfg (A.dsk v) q) {e : Edg A.n},
      e.1 ∉ exc → tip e ∉ exc → t.OrderScales C₀ b Cs →
      (∀ v ∉ exc, ∀ i, ‖(ξ v).P i‖ ≤ (A.m : ℝ) ^ p₀) →
        ∀ {Zn : Finset (Site L)}, t.lineZone ξ e 1 ∪ t.lineZone ξ e 4 ⊆ Zn →
          ∃ (k : ℕ) (c : Fin k → ℝ) (P₁ P₂ : Fin k → Op (Site L) q), (∀ j, 0 ≤ c j) ∧
            (∀ j, (P₁ j).PosSemidef ∧ SupportedOn {x ∈ Zn \ A.corr e | A.sq x = side1 e} (P₁ j)) ∧
            (∀ j, (P₂ j).PosSemidef ∧ SupportedOn {x ∈ Zn \ A.corr e | A.sq x = side2 e} (P₂ j)) ∧
            RelOrder ((A.m : ℝ) ^ (-a)) (∑ j, (c j : ℂ) • (P₁ j * P₂ j))
              (cutWeight (A.corr e) (t.ecutGate H exc ξ e) (t.cRin H exc ξ e)) := by
  obtain ⟨C₁, hC₁, g₁⟩ := exists_comparison ρ₀ q ha hp₀ Cs
  obtain ⟨κ, -, g₂⟩ := exists_quiet ρ₀ M Cs
  obtain ⟨C₂, hC₂, g₂⟩ := g₂ ha hp₀
  obtain ⟨C₃, c, hC₃, hc, g₃⟩ := exists_cutRegular_corridor ρ₀ M Cs
  have hcc : 0 ≤ 1 / c := by positivity
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, C₀ = C₁ + C₂ + C₃ + 1 / c + (a + 1) + 128 := ⟨_, rfl⟩
  have c₁ : C₁ ≤ C₀ := by linarith
  have c₂ : C₂ ≤ C₀ := by linarith
  have c₃ : C₃ ≤ C₀ := by linarith
  have c₄ : 1 / c ≤ C₀ := by linarith
  have c₅ : a + 1 ≤ C₀ := by linarith
  have c₆ : 128 ≤ C₀ := by linarith
  clear hC₀
  refine ⟨C₀, by linarith, ?_⟩
  intro L _ b G hM A t H exc ξ e h₁ h₂ hsc hcap Zn hZn
  have hb := WeightedEvolution.strength_nonneg H
  have S := hsc.sizes hb c₆
  obtain ⟨hs0, hm0, hsm', hCx, hy, hxs, hm, hX1⟩ := S.basic
  have hP := g₁ H ξ h₁ h₂ (hsc.mono hb c₁) hcap
  obtain ⟨hQ, hq, herr, hΛ, hδ⟩ := g₂ hM H ξ h₁ h₂ (hsc.mono hb c₂) hcap
  have hreg := g₃ H t hM (hsc.mono hb c₃).cells hsc.tight hsc.pitch ξ h₁ h₂ (t.ecutGate_op H exc ξ e)
  -- the error of the regular amplitude
  have hε : Real.exp (-(c * (G.s * Real.log G.s))) ≤ (A.m : ℝ) ^ (-(a + 1)) := by
    refine le_trans (Real.exp_le_exp.mpr (neg_le_neg ?_)) (S.rpow_le c₅).2
    have h₃ : 1 ≤ c * Real.log G.s := by
      have := c₄.trans hCx
      rwa [div_le_iff₀' hc] at this
    calc (G.s : ℝ) ^ (1 / 4 : ℝ) ≤ 1 * G.s := by linarith [S.roots.2.1]
      _ ≤ c * Real.log G.s * G.s := mul_le_mul_of_nonneg_right h₃ hs0.le
      _ = _ := by ring
  obtain ⟨k, c', P₁, P₂, hc', hP₁, hP₂, hrel⟩ := order_corridor hQ (ecutGate_eq_mul h₁ h₂)
    (disjoint_lcutGate h₁ h₂) (fun θ => withFields_isHermitian _ θ) (fun θ => onTwoArms_gates h₁ h₂ θ) hq hreg
    (by rw [corr_sdiff_innerCorr]; exact hP.mono Subset.rfl hΛ le_rfl) (herr _ hε) hδ
  refine ⟨k, c', P₁, P₂, hc', fun j => ⟨(hP₁ j).1, (hP₁ j).2.mono fun x hx => ?_⟩,
    fun j => ⟨(hP₂ j).1, (hP₂ j).2.mono fun x hx => ?_⟩, hrel⟩
  · obtain ⟨h₃, h₄⟩ := mem_sdiff.mp hx
    have h₅ := supp_lcutGate h₁ h₂ 4 h₃
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hZn (mem_union_right _ h₅), h₄⟩, (t.sq_of_mem_lineZone ξ e).1 x h₅⟩
  · obtain ⟨h₃, h₄⟩ := mem_sdiff.mp hx
    have h₅ := supp_lcutGate h₁ h₂ 1 h₃
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hZn (mem_union_left _ h₅), h₄⟩, (t.sq_of_mem_lineZone ξ e).2 x h₅⟩

open MeshData SeamScales in
/-- **The relative order at the corridors, in the form for the second pass.** The exponents are natural
numbers, the zone of the cut consists of the bands of the edge, and the gate `g` can be any gate with the
matrix `t.cg H exc ξ e`. The conditions on the lengths are the fields of `OrderScales`. For the lengths of
`MeshScales.lean`, as in `exists_firstPass`, they follow from `exists_orderScales`. -/
theorem exists_order_corridor_band (ρ₀ q : ℕ) [NeZero q] (Cs a p₀ : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {L : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q ρ₀ b) {G : Scales L ρ₀} {A : MeshData G}
      (t : SeamScales A), t.h₀ ≤ Cs * G.s → G.s ^ 5 ≤ Cs * t.kw → G.M = 10000 → C * (1 + b) ≤ Real.log G.s →
      Real.log A.m ≤ (G.s : ℝ) ^ (1 / 8 : ℝ) → (A.w : ℝ) ≤ (G.s : ℝ) ^ (1 / 8 : ℝ) →
        ∀ {exc : Finset (Vtx A.n)} (ξ : ∀ v, Cfg (A.dsk v) q),
          (∀ v ∉ exc, ∀ i, ‖(ξ v).P i‖ ≤ (A.m : ℝ) ^ p₀) →
          ∀ {e : Edg A.n}, e.1 ∉ exc → tip e ∉ exc → ∀ {g : Gate (Site L) q}, g.op = t.cg H exc ξ e →
            ∃ (k : ℕ) (c : Fin k → ℝ) (P₁ P₂ : Fin k → Op (Site L) q), (∀ j, 0 ≤ c j) ∧
              (∀ j, (P₁ j).PosSemidef ∧ SupportedOn {x ∈ A.band e \ A.corr e | A.sq x = side1 e} (P₁ j)) ∧
              (∀ j, (P₂ j).PosSemidef ∧ SupportedOn {x ∈ A.band e \ A.corr e | A.sq x = side2 e} (P₂ j)) ∧
              RelOrder (1 / (A.m : ℝ) ^ a) (∑ j, (c j : ℂ) • (P₁ j * P₂ j))
                (cutWeight (A.corr e) g (t.cRin H exc ξ e)) := by
  obtain ⟨C, hC, h⟩ := exists_order_corridor ρ₀ 10000 q (a := a) (p₀ := p₀) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) Cs
  refine ⟨C, hC, ?_⟩
  intro L _ b H G A t hh hk hM hs hm hw exc ξ hcap e h₁ h₂ g hg
  obtain ⟨k, c, P₁, P₂, h₃, h₄, h₅, h₆⟩ := h hM (t := t) H ξ h₁ h₂ ⟨⟨hh, hk⟩, hs, hw, hm⟩
    (fun v hv i => by rw [Real.rpow_natCast]; exact hcap v hv i) (t.lineZone_subset_band ξ e)
  have e₁ : (A.m : ℝ) ^ (-(a : ℝ)) = 1 / (A.m : ℝ) ^ a := by
    rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast, one_div]
  have e₂ : cutWeight (A.corr e) g (t.cRin H exc ξ e) =
      cutWeight (A.corr e) (t.ecutGate H exc ξ e) (t.cRin H exc ξ e) := by
    rw [cutWeight, cutWeight, hg, ecutGate_op]
  rw [e₁] at h₆
  exact ⟨k, c, P₁, P₂, h₃, h₄, h₅, by rw [e₂]; exact h₆⟩

/-! ### The lengths of `MeshScales.lean` -/

/-- **The lengths of `MeshScales.lean` satisfy the conditions** `OrderScales`, for every constant `C₀`, if
`log s ≥ C (1 + b)`. The condition `t.Tight Cs` holds for the parameters of
`SeamScales.exists_tight_of_lengths`, and the upper bound for the pitch `m` is that of
`LengthConsts.exists_meshData`. -/
theorem exists_orderScales (K : LengthConsts) (C₀ : ℝ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {L ρ₀ : ℕ} {G : Scales L ρ₀} {b : ℝ} (h : K.Good (1 + b) G.s ρ₀) (hM : G.M = 10000)
      (hL : 100 * K.ringRadius (1 + b) G.s ≤ L) {A : MeshData G} {t : SeamScales A} {Cs : ℕ},
      C * (1 + b) ≤ Real.log G.s → A.toDiskLengths = K.diskLengths (1 + b) G h hM hL →
        A.m ≤ 10 ^ 8 * K.ringRadius (1 + b) G.s → t.Tight Cs → t.OrderScales C₀ b Cs := by
  obtain ⟨C₁, hC₁, h₁⟩ := K.exists_log_ringRadius_le
  obtain ⟨B, hB, h₂⟩ := CorridorOrder.exists_pow_le_exp 4 4096
  have hw := K.one_le_Cw
  have h10 : 0 ≤ Real.log 10 := Real.log_nonneg (by norm_num)
  have hC₀ := abs_nonneg C₀
  obtain ⟨D, hD⟩ : ∃ D, D = 1 + |C₀| + 2 * K.Cw + 2 * C₁ + 16 * Real.log 10 + 8 * B := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := by linarith
  refine ⟨D, hD1, ?_⟩
  intro L ρ₀ G b h hM hL A t Cs hs hA hm ht
  have hy := h.one_le_y
  have hs0 : (0 : ℝ) < G.s := by exact_mod_cast G.s_pos
  set y := 1 + b with hy'
  set x := Real.log G.s with hx
  have hDx : D ≤ x := (le_mul_of_one_le_right (by linarith) hy).trans hs
  have hx1 : 1 ≤ x := hD1.trans hDx
  have hyx : y ≤ x := (le_mul_of_one_le_left (by linarith) hD1).trans hs
  have use : ∀ {c : ℝ}, c ≤ D → c * y ≤ x := fun hc => (mul_le_mul_of_nonneg_right hc (by linarith)).trans hs
  have h8 : x ^ 4 ≤ (G.s : ℝ) ^ (1 / 8 : ℝ) := by
    rw [CorridorOrder.rpow_eq_exp hs0, ← hx]
    have := h₂ (x / 8) (by linarith)
    rw [div_pow] at this
    rw [show (1 / 8 : ℝ) * x = x / 8 by ring]
    linarith
  refine ⟨ht, use (by linarith [le_abs_self C₀]), le_trans ?_ h8, le_trans ?_ h8⟩
  · -- the radius of the openings
    have e : A.w = K.width y G.s := by rw [hA]; rfl
    rw [e]
    calc (K.width y G.s : ℝ) ≤ 2 * (K.Cw * y * x ^ 2) := h.width_le
      _ = 2 * K.Cw * y * x ^ 2 := by ring
      _ ≤ x * x ^ 2 := mul_le_mul_of_nonneg_right (use (by linarith)) (sq_nonneg x)
      _ = x ^ 3 := by ring
      _ ≤ x ^ 4 := pow_le_pow_right₀ hx1 (by norm_num)
  · -- the pitch
    obtain ⟨hr, h₃⟩ := h₁ h
    have hr' : (0 : ℝ) < K.ringRadius y G.s := by exact_mod_cast hr
    have hm0 : (0 : ℝ) < A.m := by
      have := A.sizes
      exact_mod_cast (by omega : 0 < A.m)
    have h₄ : 2 * C₁ * (y ^ 2 * x ^ 2) ≤ x ^ 4 := by
      calc 2 * C₁ * (y ^ 2 * x ^ 2) = 2 * C₁ * y * y * x ^ 2 := by ring
        _ ≤ x * x * x ^ 2 := by
            have := use (c := 2 * C₁) (by linarith)
            gcongr
        _ = x ^ 4 := by ring
    have h₅ : 16 * Real.log 10 ≤ x ^ 4 := by
      calc 16 * Real.log 10 ≤ x := by linarith
        _ ≤ x ^ 4 := le_self_pow₀ hx1 (by norm_num)
    calc Real.log A.m ≤ Real.log (10 ^ 8 * K.ringRadius y G.s) := Real.log_le_log hm0 (by exact_mod_cast hm)
      _ = 8 * Real.log 10 + Real.log (K.ringRadius y G.s) := by
          rw [Real.log_mul (by positivity) hr'.ne', Real.log_pow]; norm_num
      _ ≤ x ^ 4 := by linarith

end GibbsDepth
