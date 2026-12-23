import GibbsDepth.SecondPass
import LocalExpectations.UniformFirstPass

/-!
# The second pass with uniform bounds and local data

`GibbsDepth.exists_secondPass` gives the cuts at all corridors, for every set `exc` of disks that are not
opened and every choice `ξ` of the replacements. This file chooses the matrices of these cuts such that those
at an edge `e` depend only on the terms of the Hamiltonian near `e` and on the replacements at the two ends of
`e`. The bounds do not depend on the size of the torus.

**The construction.** For an edge `e` and a choice `ξ`, `atEnds e ξ` is the choice with the same replacements
at the two ends of `e` and with fixed replacements at all other junctions, and `nearEdge H e` is the
restriction of the Hamiltonian to the terms near `e`. `exists_corridor_data` applies Proposition 10 of the
thermal decomposition and the relative order to these data, with `exc = ∅`. By
`UniformLocality.corridor_linked` the resulting gates satisfy the relation of the second pass for `H` and for
all `exc` and `ξ`.

* `CorridorData`, `CorridorData.pass`, `corridorPass`: the second pass for given gates and references.
* `exists_corridor_data`: the gates and the reference for one edge and one choice, with uniform bounds.
* `exists_uniformSecondPass`: the second pass for all Hamiltonians, with uniform bounds and local data.
* `exists_corridor_data_sized`, `exists_uniformSecondPass_sized`: the same with explicit bounds. The
  logarithms of all bounds are at most a multiple of `(1 + b) (m + 1)²`.
-/

noncomputable section
open Matrix Finset GibbsDepth
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace LocalExpectations.UniformSecondPass
open OrientedBase Schedule Assembly MeshData DiskData SeamScales MeshTransport
open UniformTerms UniformLocality UniformFirstPass

/-! ### The replacements at the two ends of an edge -/

section Ends
variable {n : ℕ} [NeZero n] {Ξ : Vtx n → Type*} [∀ v, Inhabited (Ξ v)]

/-- The replacements at the two ends of the edge `e`, with fixed replacements at all other junctions. -/
def atEnds (e : Edg n) (ξ : ∀ v, Ξ v) : ∀ v, Ξ v := fun v => if v = e.1 ∨ v = tip e then ξ v else default

omit [NeZero n] in
theorem atEnds_apply {e : Edg n} {ξ : ∀ v, Ξ v} {v : Vtx n} (h : v = e.1 ∨ v = tip e) :
    atEnds e ξ v = ξ v := if_pos h

omit [NeZero n] in
/-- The choice depends only on the replacements at the two ends. -/
theorem atEnds_congr {e : Edg n} {ξ ξ' : ∀ v, Ξ v} (h₁ : ξ e.1 = ξ' e.1) (h₂ : ξ (tip e) = ξ' (tip e)) :
    atEnds e ξ = atEnds e ξ' := funext fun v => by
  by_cases h : v = e.1 ∨ v = tip e
  · rw [atEnds_apply h, atEnds_apply h]
    rcases h with rfl | rfl
    exacts [h₁, h₂]
  · rw [atEnds, atEnds, if_neg h, if_neg h]

omit [NeZero n] in
theorem atEnds_atEnds (e : Edg n) (ξ : ∀ v, Ξ v) : atEnds e (atEnds e ξ) = atEnds e ξ :=
  atEnds_congr (atEnds_apply (.inl rfl)) (atEnds_apply (.inr rfl))

end Ends

section Near
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {b cap : ℝ}

/-- The choices of the replacements with fields of norm at most `cap`. -/
abbrev Choices (A : MeshData G) (q : ℕ) (cap : ℝ) :=
  {ξ : ∀ v, Cfg (A.dsk v) q // ∀ v i, ‖(ξ v).P i‖ ≤ cap}

/-- The same choice at the two ends of the edge, with opened disks without fields at all other junctions. -/
def Choices.atEnds (hcap : 0 ≤ cap) (e : Edg A.n) (ξ : Choices A q cap) : Choices A q cap :=
  ⟨UniformSecondPass.atEnds e ξ.1, fun v i => by
    by_cases h : v = e.1 ∨ v = tip e
    · rw [atEnds_apply h]; exact ξ.2 v i
    · rw [UniformSecondPass.atEnds, if_neg h]
      change ‖(0 : Op (Site L) q)‖ ≤ cap
      rwa [norm_zero]⟩

/-- **The neighborhood of an edge**: the corridor with its bands, and the neighborhoods of the two disks at
its ends. -/
def edgeSet (A : MeshData G) (e : Edg A.n) : Finset (Site L) :=
  A.band e ∪ A.corr e ∪ (A.vtxBall e.1 (2 * A.r) ∪ A.vtxBall (tip e) (2 * A.r))

/-- **The restriction of the Hamiltonian to the neighborhood of an edge.** The matrices of the second pass at
`e` are chosen for this Hamiltonian. -/
def nearEdge (H : Interaction L q ρ₀ b) (e : Edg A.n) : Interaction L q ρ₀ b :=
  H.only fun Z => Z ⊆ edgeSet A e

theorem nearEdge_congr {H H' : Interaction L q ρ₀ b} {e : Edg A.n}
    (h : ∀ Z ⊆ edgeSet A e, H.term Z = H'.term Z) : nearEdge (A := A) H e = nearEdge H' e := only_congr h

theorem nearEdge_term' (H : Interaction L q ρ₀ b) (e : Edg A.n) :
    ∀ Z ⊆ edgeSet A e, H.term Z = (nearEdge (A := A) H e).term Z := fun _ hZ =>
  (Interaction.only_term_of_pos (H := H) (A := fun Z => Z ⊆ edgeSet A e) hZ).symm

/-- The restriction has the same terms near the corridor. -/
theorem nearEdge_term (H : Interaction L q ρ₀ b) (e : Edg A.n) :
    ∀ Z ⊆ A.band e ∪ A.corr e, H.term Z = (nearEdge (A := A) H e).term Z := fun Z hZ =>
  nearEdge_term' H e Z (hZ.trans subset_union_left)

theorem nearEdge_nearEdge (H : Interaction L q ρ₀ b) (e : Edg A.n) :
    nearEdge (A := A) (nearEdge (A := A) H e) e = nearEdge H e :=
  nearEdge_congr fun _ hZ => (nearEdge_term' H e _ hZ).symm

end Near

/-! ### The pass for given operations -/

section Pass
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {b : ℝ}

/-- **The operations at all tested corridors.** The gates `T e`, `K e` and the references `S e` have the
properties of the second pass for the amplitude `t.mamp exc ξ H`. -/
structure CorridorData (t : SeamScales A) (H : Interaction L q ρ₀ b) (exc : Finset (Vtx A.n))
    (ξ : ∀ v, Cfg (A.dsk v) q) (δ Λ : ℝ) where
  T : Tested exc → Gate (Site L) q
  K : Tested exc → Gate (Site L) q
  S : Tested exc → Op (Site L) q
  supp_T : ∀ e, (T e).supp ⊆ A.band e.1
  supp_K : ∀ e, (K e).supp ⊆ A.band e.1
  supp_S : ∀ e, SupportedOn (A.band e.1 \ A.corr e.1) (S e)
  linked : ∀ e, (T e).op * (t.cRO H exc ξ * cprod univ fun e : Tested exc => t.cRin H exc ξ e.1) * (K e).op =
    (t.cRO H exc ξ * cprod univ fun e : Tested exc => t.cRin H exc ξ e.1) * t.cg H exc ξ e.1
  order_le : ∀ e, ((1 - δ : ℝ) : ℂ) • S e ≤ (K e).op * (K e).opᴴ
  le_order : ∀ e, (K e).op * (K e).opᴴ ≤ ((1 + δ : ℝ) : ℂ) • S e
  transport : ∀ e : Tested exc, Moves (frame (fun e : Tested exc => t.cu H exc ξ e.1) (fun e => (T e).op)
    (t.cRO H exc ξ) fun e : Tested exc => t.cRin H exc ξ e.1) (A.band e.1) (A.corrCone exc e.1) Λ

variable {t : SeamScales A} {H : Interaction L q ρ₀ b} {exc : Finset (Vtx A.n)} {ξ : ∀ v, Cfg (A.dsk v) q}
  {δ Λ : ℝ}

/-- The cuts at all tested corridors with given operations. -/
def CorridorData.pass (F : CorridorData t H exc ξ δ Λ) : CutPass (Site L) q (Tested exc) δ Λ edgeColors where
  A := t.mamp exc ξ H
  N := fun e => A.corr e.1
  zone := fun e => A.band e.1
  cone := fun e => A.corrCone exc e.1
  u := fun e => t.cu H exc ξ e.1
  g := fun e => t.cg H exc ξ e.1
  T := fun e => (F.T e).op
  K := fun e => (F.K e).op
  S := F.S
  RO := t.cRO H exc ξ
  Rin := fun e => t.cRin H exc ξ e.1
  color := fun e => edgeColor e.1
  disjoint := fun _ _ h => (disjoint_corr fun h' => h (Subtype.ext h')).mono
    (union_comm _ _).le (union_comm _ _).le
  zone_subset := (t.corridor_cones exc).1
  cone_disjoint := (t.corridor_cones exc).2.1
  supp_u := fun e => (t.corridor_ratios H ξ e.2.1 e.2.2).1.mono (t.lineZone_subset_band ξ e.1)
  unitary_u := fun e => (t.corridor_ratios H ξ e.2.1 e.2.2).2.1
  supp_g := fun e => (t.corridor_ratios H ξ e.2.1 e.2.2).2.2.1.mono (t.lineZone_subset_band ξ e.1)
  isUnit_g := fun e => (t.corridor_ratios H ξ e.2.1 e.2.2).2.2.2
  supp_T := fun e => (F.T e).supp_op.mono (F.supp_T e)
  isUnit_T := fun e => LinkedCutAux.isUnit_op (F.T e)
  supp_K := fun e => (F.K e).supp_op.mono (F.supp_K e)
  supp_S := F.supp_S
  supp_RO := fun e => (t.corridor_cut H exc ξ).2.1.mono (compl_subset_compl.mpr
    ((subset_biUnion_of_mem (fun e : Tested exc => A.corr e.1) (mem_univ e)).trans subset_union_left))
  isUnit_RO := isUnit_part t H exc ξ _
  supp_Rin := (t.corridor_cut H exc ξ).2.2
  isUnit_Rin := fun _ => isUnit_part t H exc ξ _
  cut := (t.corridor_cut H exc ξ).1
  linked := F.linked
  order_le := F.order_le
  le_order := F.le_order
  transport := F.transport

/-- The bounds of the pass from the bounds of the gates `K e` and from the references. -/
theorem CorridorData.passBounds (F : CorridorData t H exc ξ δ Λ) {B B' : ℝ} (hB : 1 ≤ B)
    (h₁ : ∀ e, ‖(F.K e).op‖ ≤ B) (h₂ : ∀ e, ‖(F.K e).op⁻¹‖ ≤ B)
    (h : ∀ e, IsReference (F.K e).op (F.S e) δ B) (hB' : 2 * B ^ 2 + 1 ≤ B') : PassBounds F.pass B' := by
  have k₀ : ∀ e, IsUnit (F.pass.K e) := fun e => LinkedCutAux.isUnit_op (F.K e)
  have k₁ : ∀ e, ‖F.pass.K e‖ ≤ B := h₁
  have k₂ : ∀ e, ‖(F.pass.K e)⁻¹‖ ≤ B := h₂
  have k₃ : ∀ e, IsReference (F.pass.K e) (F.pass.S e) δ B := h
  exact passBounds_of hB k₀ k₁ k₂ k₃ hB'

variable {δ₁ Λ₁ η cap : ℝ} {c₁ ρ : ℕ} {D : DiskPass q A.sq δ₁ Λ₁ c₁ η ρ} {cfg : ∀ v, D.Ξ v → Cfg (A.dsk v) q}

/-- A reference that is a sum of products of positive operators on the two sides is separable. -/
theorem CorridorData.separable (F : CorridorData t H exc ξ δ Λ) {N : ℕ} {P₁ P₂ : Fin N → Op (Site L) q}
    {B : ℝ} (hB : 0 ≤ B) {e : Tested exc} (h₁ : ∀ j, (B : ℂ) • (1 : Op (Site L) q) ≤ P₁ j ∧
      SupportedOn {x ∈ A.band e.1 \ A.corr e.1 | A.sq x = side1 e.1} (P₁ j))
    (h₂ : ∀ j, (B : ℂ) • (1 : Op (Site L) q) ≤ P₂ j ∧
      SupportedOn {x ∈ A.band e.1 \ A.corr e.1 | A.sq x = side2 e.1} (P₂ j))
    (hS : F.S e = ∑ j, P₁ j * P₂ j) : ∃ (k : ℕ) (a : Fin k → ℝ) (P₁ P₂ : Fin k → Op (Site L) q),
      (∀ j, 0 ≤ a j) ∧
      (∀ j, (P₁ j).PosSemidef ∧ SupportedOn {x ∈ A.band e.1 \ A.corr e.1 | A.sq x = side1 e.1} (P₁ j)) ∧
      (∀ j, (P₂ j).PosSemidef ∧ SupportedOn {x ∈ A.band e.1 \ A.corr e.1 | A.sq x = side2 e.1} (P₂ j)) ∧
      F.S e = ∑ j, (a j : ℂ) • (P₁ j * P₂ j) := by
  have hpos : ∀ {X : Op (Site L) q}, (B : ℂ) • (1 : Op (Site L) q) ≤ X → X.PosSemidef := fun {X} h => by
    have h7 := OrderOnSpins.smul_mono_left (S := (1 : Op (Site L) q)) PosSemidef.one hB
    rw [Complex.ofReal_zero, zero_smul] at h7
    exact nonneg_iff_posSemidef.mp (h7.trans h)
  refine ⟨N, fun _ => 1, P₁, P₂, fun _ => zero_le_one, fun j => ⟨hpos (h₁ j).1, (h₁ j).2⟩,
    fun j => ⟨hpos (h₂ j).1, (h₂ j).2⟩, ?_⟩
  rw [hS]
  exact sum_congr rfl fun j _ => by rw [Complex.ofReal_one, one_smul]

/-- **The second pass with given operations**, over a first pass with the properties `IsFirstPass`. -/
def corridorPass (hD : IsFirstPass t H cap D cfg) (hρ : 10 * A.m ≤ ρ) (exc : Finset (Vtx A.n))
    (ξ : ∀ v, D.Ξ v) (F : CorridorData t H exc (fun v => cfg v (ξ v)) δ Λ)
    (sep : ∀ e : Tested exc, ∃ (k : ℕ) (a : Fin k → ℝ) (P₁ P₂ : Fin k → Op (Site L) q), (∀ j, 0 ≤ a j) ∧
      (∀ j, (P₁ j).PosSemidef ∧ SupportedOn {x ∈ A.band e.1 \ A.corr e.1 | A.sq x = side1 e.1} (P₁ j)) ∧
      (∀ j, (P₂ j).PosSemidef ∧ SupportedOn {x ∈ A.band e.1 \ A.corr e.1 | A.sq x = side2 e.1} (P₂ j)) ∧
      F.S e = ∑ j, (a j : ℂ) • (P₁ j * P₂ j))
    (fresh : ∀ e, F.pass.Fresh e ∅ ∅ η) : CorridorPass D δ Λ edgeColors exc ξ :=
  have hunused : D.unused exc = excᶜ.biUnion A.unused := by
    rw [DiskPass.unused, hD.inside, hD.used]; rfl
  { F.pass with
    A_eq := by
      change t.mamp exc (fun v => cfg v (ξ v)) H = _
      rw [DiskPass.opened, hD.left, hD.right, hD.outside, hD.inner, cprod_congr fun v _ => hD.repl v (ξ v),
        opened_eq]
    separable := sep
    fresh := fresh
    avoid_unused := fun e => by rw [hunused]; exact (t.corridor_cones exc).2.2.1 e
    avoid_exc := fun e v hv => by
      rw [hD.zone]
      exact ((t.corridor_cones exc).2.2.2.1 e v hv).mono_right ((A.bandW_subset_vtxBall v).trans
        (vtxBall_mono (by have := A.toDiskLengths.scales; omega)))
    components := fun good lab h₁ h₂ => by
      rw [hunused]; exact t.components H exc (fun v => cfg v (ξ v)) good lab h₁ h₂
    squares := fun e x hx => sq_of_mem_corr ((union_comm _ _).le hx)
    diam_cone := fun e => ((t.corridor_cones exc).2.2.2.2 e).mono (by omega) }

/-- The geometry of the pass depends only on the mesh and on the set `exc`. -/
theorem corridorPass_geometry (hD : IsFirstPass t H cap D cfg) (hρ : 10 * A.m ≤ ρ) (exc : Finset (Vtx A.n))
    (ξ : ∀ v, D.Ξ v) (F : CorridorData t H exc (fun v => cfg v (ξ v)) δ Λ)
    (sep : ∀ e : Tested exc, ∃ (k : ℕ) (a : Fin k → ℝ) (P₁ P₂ : Fin k → Op (Site L) q), (∀ j, 0 ≤ a j) ∧
      (∀ j, (P₁ j).PosSemidef ∧ SupportedOn {x ∈ A.band e.1 \ A.corr e.1 | A.sq x = side1 e.1} (P₁ j)) ∧
      (∀ j, (P₂ j).PosSemidef ∧ SupportedOn {x ∈ A.band e.1 \ A.corr e.1 | A.sq x = side2 e.1} (P₂ j)) ∧
      F.S e = ∑ j, (a j : ℂ) • (P₁ j * P₂ j))
    (fresh : ∀ e, F.pass.Fresh e ∅ ∅ η) :
    (corridorPass hD hρ exc ξ F sep fresh).N = (fun e => A.corr e.1) ∧
      (corridorPass hD hρ exc ξ F sep fresh).zone = (fun e => A.band e.1) ∧
        (corridorPass hD hρ exc ξ F sep fresh).cone = (fun e => A.corrCone exc e.1) ∧
          (corridorPass hD hρ exc ξ F sep fresh).color = fun e => edgeColor e.1 := ⟨rfl, rfl, rfl, rfl⟩

end Pass

/-! ### The second pass with uniform bounds -/

/-- The change of the reference, for matrices `K` with the bound `B`. -/
theorem error_bounds {B X β : ℝ} {m : ℕ} (a : ℕ) (hX : ((m : ℝ) + 1) ^ 2 ≤ X) (hB : 1 ≤ B)
    (hB' : B ≤ Real.exp (β * X)) : 1 / (2 * ((m : ℝ) + 1) ^ a) * B⁻¹ ≤ 1 ∧
      (1 / (2 * ((m : ℝ) + 1) ^ a) * B⁻¹)⁻¹ ≤ Real.exp ((2 + a + β) * X) := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hX1 : 1 ≤ X := le_trans (by nlinarith) hX
  have h₁ : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ a := one_le_pow₀ (by linarith)
  refine ⟨mul_le_one₀ ?_ (by positivity) (inv_le_one_of_one_le₀ hB), ?_⟩
  · rw [div_le_one (by positivity)]; linarith
  have h₂ : ((m : ℝ) + 1) ^ a ≤ Real.exp (a * X) := by
    have h₃ : (m : ℝ) + 1 ≤ Real.exp X := by nlinarith [Real.add_one_le_exp X]
    calc ((m : ℝ) + 1) ^ a ≤ Real.exp X ^ a := pow_le_pow_left₀ (by linarith) h₃ a
      _ = _ := (Real.exp_nat_mul _ _).symm
  have e : (1 / (2 * ((m : ℝ) + 1) ^ a) * B⁻¹)⁻¹ = 2 * ((m : ℝ) + 1) ^ a * B := by field_simp
  rw [e]
  exact mul_le_exp_mul (by linarith) (mul_le_exp_mul (by positivity) (le_exp_mul zero_le_two hX1) h₂) hB'

/-- The operations at one corridor for one choice of the replacements, with explicit bounds. -/
theorem exists_corridor_data_sized (ρ₀ q : ℕ) [NeZero q] (Cs a p : ℕ) :
    ∃ (κ C₀ C' : ℝ), 1 ≤ κ ∧ 1 ≤ C₀ ∧ 0 ≤ C' ∧ ∀ (m : ℕ) (b : ℝ), 0 ≤ b → ∃ lo : ℝ, 0 < lo ∧
      lo⁻¹ ≤ Real.exp (C' * ((1 + b) * ((m : ℝ) + 1) ^ 2)) ∧
      ∀ {L : ℕ} [NeZero L] (H : Interaction L q ρ₀ b) {G : Scales L ρ₀} {A : MeshData G} (t : SeamScales A),
        A.m ≤ m → G.M = 10000 → C₀ * (1 + b) ≤ Real.log G.s → A.DiskScale → t.OrderScales 1 b Cs →
          ∀ (ξ : ∀ v, Cfg (A.dsk v) q), (∀ v i, ‖(ξ v).P i‖ ≤ (A.r : ℝ) ^ p) →
            ∀ e : Tested (∅ : Finset (Vtx A.n)), ∃ (T D K : Gate (Site L) q)
              (Q₁ Q₂ : Fin (termNumber q (m ^ 2)) → Op (Site L) q),
              (t.corridorCut H ∅ ξ e).Linked T D K (Real.exp (-((G.s : ℝ) ^ (1 / 5 : ℝ))))
                (κ * (1 + b) * A.m) ∧ T.CostLE ((A.m : ℝ) ^ (p + 4)) ∧
              (∀ j, (lo : ℂ) • (1 : Op (Site L) q) ≤ Q₁ j ∧
                SupportedOn {x ∈ A.band e.1 \ A.corr e.1 | A.sq x = side1 e.1} (Q₁ j)) ∧
              (∀ j, (lo : ℂ) • (1 : Op (Site L) q) ≤ Q₂ j ∧
                SupportedOn {x ∈ A.band e.1 \ A.corr e.1 | A.sq x = side2 e.1} (Q₂ j)) ∧
              IsReference K.op (∑ j, Q₁ j * Q₂ j) (1 / (A.m : ℝ) ^ a) (2 * Real.exp (κ * (1 + b) * m)) := by
  obtain ⟨κ, hκ, h₁⟩ := exists_corridor_linked ρ₀ 10000 Cs
  obtain ⟨C₁, hC₁, h₁⟩ := h₁ p
  obtain ⟨C₃, hC₃, h₃⟩ := exists_order_corridor_band ρ₀ q Cs (a + 1) p
  have ha₀ : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  refine ⟨κ, C₁ + C₃ + (20 * (a + 1 : ℕ) + 1000), 5 * q + 18 + (8 + 2 * κ) + 2 * (2 + a + (8 + 2 * κ)), hκ,
    by push_cast; linarith, by positivity, fun m b hb => ?_⟩
  set BK : ℝ := 2 * Real.exp (κ * (1 + b) * m) with hBK
  have hm₀ : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hBK1 : 1 ≤ BK := by
    have : 1 ≤ Real.exp (κ * (1 + b) * m) := Real.one_le_exp (by positivity)
    linarith
  set ε : ℝ := 1 / (2 * ((m : ℝ) + 1) ^ a) * (2 * BK ^ 2)⁻¹ with hε
  have hε0 : 0 < ε := by positivity
  refine ⟨corridorLow q (m ^ 2) (2 * BK ^ 2) ε, corridorLow_pos (by positivity) hε0, ?_, ?_⟩
  · have hBK3 := two_mul_sq_exp_le (m := m) (by linarith : 0 ≤ κ) hb
    have hBK4 : 1 ≤ 2 * BK ^ 2 := by nlinarith
    obtain ⟨hε3, hε4⟩ := error_bounds a (sq_le_unit (m := m) hb).1 hBK4 hBK3
    exact inv_corridorLow_le (sq_le_unit hb).1 hBK4 hε0 hε3 hBK3 hε4
  intro L _ H G A t hAm hM hs hdisk hord ξ hcap e
  have ht := hord.tight
  push_cast at hs
  have use : ∀ {C : ℝ}, C ≤ C₁ + C₃ + (20 * (a + 1) + 1000) → C * (1 + b) ≤ Real.log G.s := fun h =>
    (mul_le_mul_of_nonneg_right h (by linarith)).trans hs
  have hsize := A.sizes
  have hrm : (A.r : ℝ) ≤ A.m := by exact_mod_cast (by omega : A.r ≤ A.m)
  have hm₁ : (1000 : ℝ) ≤ A.m := by exact_mod_cast hsize.2.2.2.2
  have hmm : (A.m : ℝ) ≤ m := by exact_mod_cast hAm
  have hscale : A.CorridorScale := ⟨hdisk.radius_ge, hord.pitch⟩
  obtain ⟨T, D, K, hT, hTc⟩ := h₁ H t (exc := ∅) hM (use (by linarith)) ht hscale fun v _ i => hcap v i
  -- the relative order
  obtain ⟨k, c, P₁, P₂, hc, hP₁, hP₂, hrel⟩ := h₃ H t ht.h₀_le ht.le_kw hM (use (by linarith))
    hscale.log_mesh_le hord.width ξ
    (fun v _ i => (hcap v i).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hrm p)) e.2.1 e.2.2
    (t.corridorCut_G H ∅ ξ e)
  have hη : Real.exp (-((G.s : ℝ) ^ (1 / 5 : ℝ))) ≤ ((A.m : ℝ) ^ (a + 1))⁻¹ :=
    exp_root_le_pow hscale (by
      have h7 : (20 * ((a : ℝ) + 1)) * (1 + b) ≤ Real.log G.s := use (by linarith)
      push_cast
      nlinarith)
  set μ : ℝ := ((A.m : ℝ) ^ (a + 1))⁻¹ with hμ
  have hμ0 : 0 < μ := by positivity
  have hμa : 1 / (A.m : ℝ) ^ a = A.m * μ := by
    rw [hμ, pow_succ]; field_simp
  have hμ1 : A.m * μ ≤ 1 := by
    rw [← hμa, div_le_one (by positivity)]
    exact one_le_pow₀ (by linarith)
  have hμ2 : 3 * μ ≤ 1 / 2 := by nlinarith
  have h7 := (hT e).order_ge
  have h8 := (hT e).order_le
  rw [t.corridorCut_Q H ∅ ξ e (t.corridorCut_G H ∅ ξ e)] at h7 h8
  have hS' := hrel.posDef.posSemidef
  have hdiv : 1 / (A.m : ℝ) ^ (a + 1) = μ := one_div _
  rw [hdiv] at hrel
  obtain ⟨h9, h10⟩ := hrel.comp hμ0.le (by linarith) (Real.exp_nonneg _) (hη.trans (by linarith)) h7 h8
  have h11 := (OrderOnSpins.smul_mono_left hS' (by linarith : 1 - 3 * μ ≤ _)).trans h9
  have h12 := h10.trans (OrderOnSpins.smul_mono_left hS' (by linarith : _ ≤ 1 + 3 * μ))
  -- the new reference
  have hn : 2 ≤ A.n := by omega
  have hdisj : Disjoint ({x ∈ A.band e.1 \ A.corr e.1 | A.sq x = side1 e.1} : Finset (Site L))
      {x ∈ A.band e.1 \ A.corr e.1 | A.sq x = side2 e.1} :=
    disjoint_left.mpr fun x hx hx' => side2_ne_side1 hn e.1
      ((mem_filter.mp hx').2.symm.trans (mem_filter.mp hx).2)
  have hcard : #(({x ∈ A.band e.1 \ A.corr e.1 | A.sq x = side1 e.1} : Finset (Site L)) ∪
      {x ∈ A.band e.1 \ A.corr e.1 | A.sq x = side2 e.1}) ≤ m ^ 2 :=
    (card_le_card (union_subset ((filter_subset _ _).trans sdiff_subset)
      ((filter_subset _ _).trans sdiff_subset))).trans
      ((CorridorLinked.card_le_sq A e.1).1.trans (Nat.pow_le_pow_left hAm 2))
  have hKb : 2 * Real.exp (κ * (1 + b) * A.m) ≤ BK :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmm (by positivity)))
      zero_le_two
  have hBK2 : (2 * BK ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have hpow : (A.m : ℝ) ^ a ≤ ((m : ℝ) + 1) ^ a := pow_le_pow_left₀ (by linarith) (by linarith) a
  have hε1 : ε ≤ 1 := by
    have h13 : 1 / (2 * ((m : ℝ) + 1) ^ a) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have := one_le_pow₀ (by linarith : (1 : ℝ) ≤ (m : ℝ) + 1) (n := a)
      linarith
    exact mul_le_one₀ h13 (by positivity) hBK2
  have hε2 : ε ≤ (1 / (A.m : ℝ) ^ a - 3 * μ) * (2 * BK ^ 2)⁻¹ := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h13 : 1 / (2 * ((m : ℝ) + 1) ^ a) ≤ 1 / (2 * (A.m : ℝ) ^ a) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have h14 : 1 / (2 * (A.m : ℝ) ^ a) = 1 / 2 * (1 / (A.m : ℝ) ^ a) := by field_simp
    rw [h14, hμa] at h13
    rw [hμa]
    nlinarith
  obtain ⟨Q₁, Q₂, h13, h14, h15⟩ := exists_corridor_reference (K := (K e).op) (B := BK)
    (δ := 1 / (A.m : ℝ) ^ a) hP₁ hP₂ hdisj hcard hc (by positivity) hμ2 (by rw [hμa]; nlinarith)
    (by rw [hμa]; exact hμ1) hBK1 hε0 hε1 hε2 hrel.posDef (LinkedCutAux.isUnit_op _)
    ((hT e).norm_κ.trans hKb) (by rw [LinkedCutAux.inv_op_eq]; exact (hT e).norm_κ_inv.trans hKb) h11 h12
  exact ⟨T e, D e, K e, Q₁, Q₂, hT e, hTc e, h13, h14, h15⟩

/-- The operations at one corridor for one choice of the replacements, with uniform bounds. -/
theorem exists_corridor_data (ρ₀ q : ℕ) [NeZero q] (Cs a p : ℕ) :
    ∃ (κ C₀ : ℝ), 1 ≤ κ ∧ 1 ≤ C₀ ∧ ∀ (m : ℕ) (b : ℝ), 0 ≤ b → ∃ lo : ℝ, 0 < lo ∧
      ∀ {L : ℕ} [NeZero L] (H : Interaction L q ρ₀ b) {G : Scales L ρ₀} {A : MeshData G} (t : SeamScales A),
        A.m ≤ m → G.M = 10000 → C₀ * (1 + b) ≤ Real.log G.s → A.DiskScale → t.OrderScales 1 b Cs →
          ∀ (ξ : ∀ v, Cfg (A.dsk v) q), (∀ v i, ‖(ξ v).P i‖ ≤ (A.r : ℝ) ^ p) →
            ∀ e : Tested (∅ : Finset (Vtx A.n)), ∃ (T D K : Gate (Site L) q)
              (Q₁ Q₂ : Fin (termNumber q (m ^ 2)) → Op (Site L) q),
              (t.corridorCut H ∅ ξ e).Linked T D K (Real.exp (-((G.s : ℝ) ^ (1 / 5 : ℝ))))
                (κ * (1 + b) * A.m) ∧ T.CostLE ((A.m : ℝ) ^ (p + 4)) ∧
              (∀ j, (lo : ℂ) • (1 : Op (Site L) q) ≤ Q₁ j ∧
                SupportedOn {x ∈ A.band e.1 \ A.corr e.1 | A.sq x = side1 e.1} (Q₁ j)) ∧
              (∀ j, (lo : ℂ) • (1 : Op (Site L) q) ≤ Q₂ j ∧
                SupportedOn {x ∈ A.band e.1 \ A.corr e.1 | A.sq x = side2 e.1} (Q₂ j)) ∧
              IsReference K.op (∑ j, Q₁ j * Q₂ j) (1 / (A.m : ℝ) ^ a) (2 * Real.exp (κ * (1 + b) * m)) := by
  obtain ⟨κ, C₀, C', h₁, h₂, -, h⟩ := exists_corridor_data_sized ρ₀ q Cs a p
  refine ⟨κ, C₀, h₁, h₂, fun m b hb => ?_⟩
  obtain ⟨lo, hlo, -, h⟩ := h m b hb
  exact ⟨lo, hlo, h⟩

/-- **The second pass for all Hamiltonians on one mesh, with explicit bounds and local data.** The gates and
the factors of the references at the edge `e` depend only on the terms contained in `edgeSet A e` and on the
replacements at the two ends of `e`. The logarithms of the number of terms and of all bounds are at most a
multiple of `(1 + b) (m + 1)²`. -/
theorem exists_uniformSecondPass_sized (ρ₀ q : ℕ) [NeZero q] (hq : 2 ≤ q) (Cs a p : ℕ) :
    ∃ C₀ C' : ℝ, 1 ≤ C₀ ∧ 0 ≤ C' ∧ ∀ (m : ℕ) (b : ℝ), 0 ≤ b → ∃ (N₂ : ℕ) (B : ℝ),
      ((N₂ : ℝ) ≤ Real.exp (C' * ((1 + b) * ((m : ℝ) + 1) ^ 2)) ∧
        B ≤ Real.exp (C' * ((1 + b) * ((m : ℝ) + 1) ^ 2))) ∧ 1 ≤ B ∧
      ∀ {L : ℕ} [NeZero L] {G : Scales L ρ₀} {A : MeshData G} (t : SeamScales A), A.m ≤ m → G.M = 10000 →
        C₀ * (1 + b) ≤ Real.log G.s → A.DiskScale → t.OrderScales 1 b Cs →
          ∀ {δ Λ : ℝ}, 1 / (A.m : ℝ) ^ a ≤ δ → (A.m : ℝ) ^ (p + 6) ≤ Λ →
            ∃ (F : ∀ (H : Interaction L q ρ₀ b) exc (ξ : Choices A q ((A.r : ℝ) ^ p)),
                CorridorData t H exc ξ.1 δ Λ)
              (P₁ P₂ : Interaction L q ρ₀ b → Choices A q ((A.r : ℝ) ^ p) → Edg A.n → Fin N₂ →
                Op (Site L) q),
              (∀ H exc ξ e, (F H exc ξ).pass.Fresh e ∅ ∅ (Real.exp (-(G.s : ℝ) ^ (1 / 8 : ℝ)))) ∧
              (∀ H exc ξ, PassBounds (F H exc ξ).pass B) ∧
              (∀ H ξ e j, ((B⁻¹ : ℝ) : ℂ) • (1 : Op (Site L) q) ≤ P₁ H ξ e j ∧
                SupportedOn {x ∈ A.band e \ A.corr e | A.sq x = side1 e} (P₁ H ξ e j)) ∧
              (∀ H ξ e j, ((B⁻¹ : ℝ) : ℂ) • (1 : Op (Site L) q) ≤ P₂ H ξ e j ∧
                SupportedOn {x ∈ A.band e \ A.corr e | A.sq x = side2 e} (P₂ H ξ e j)) ∧
              (∀ H exc ξ e, (F H exc ξ).S e = ∑ j, P₁ H ξ e.1 j * P₂ H ξ e.1 j) ∧
              ∀ H H' exc exc' ξ ξ' (e : Edg A.n) (h : e.1 ∉ exc ∧ tip e ∉ exc)
                (h' : e.1 ∉ exc' ∧ tip e ∉ exc'), (∀ Z ⊆ edgeSet A e, H.term Z = H'.term Z) →
                  ξ.1 e.1 = ξ'.1 e.1 → ξ.1 (tip e) = ξ'.1 (tip e) →
                    (F H exc ξ).T ⟨e, h⟩ = (F H' exc' ξ').T ⟨e, h'⟩ ∧
                    (F H exc ξ).K ⟨e, h⟩ = (F H' exc' ξ').K ⟨e, h'⟩ ∧
                      P₁ H ξ e = P₁ H' ξ' e ∧ P₂ H ξ e = P₂ H' ξ' e := by
  obtain ⟨κ, C₁, C', hκ, hC₁, hC', h₁⟩ := exists_corridor_data_sized ρ₀ q Cs a p
  obtain ⟨C₂, hC₂, h₂⟩ := exists_corridor_fresh ρ₀ 10000 Cs q hq hκ
  obtain ⟨C₄, hC₄, h₄⟩ := exists_corridor_transport_pow ρ₀ 10000
  have hq₀ : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  refine ⟨C₁ + C₂ + C₄ + 1000, 8 + 2 * κ + C' + 2 + (2 * q + 2), by linarith, by linarith, fun m b hb => ?_⟩
  obtain ⟨lo, hlo, hlo₁, h₁⟩ := h₁ m b hb
  obtain ⟨u₁, u₂, -⟩ := sq_le_unit (m := m) hb
  set BK : ℝ := 2 * Real.exp (κ * (1 + b) * m) with hBK
  have hm₀ : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hBK1 : 1 ≤ BK := by
    have : 1 ≤ Real.exp (κ * (1 + b) * m) := Real.one_le_exp (by positivity)
    linarith
  have hlo' : 0 < lo⁻¹ := by positivity
  have hBB : 2 * BK ^ 2 + 1 ≤ 2 * BK ^ 2 + 1 + lo⁻¹ := by linarith
  have hloB : (2 * BK ^ 2 + 1 + lo⁻¹)⁻¹ ≤ lo := by
    rw [inv_le_comm₀ (by positivity) hlo]
    have : 0 ≤ 2 * BK ^ 2 := by positivity
    linarith
  refine ⟨termNumber q (m ^ 2), 2 * BK ^ 2 + 1 + lo⁻¹, ⟨(termNumber_le_exp q m u₁).trans
    (exp_mul_mono (by linarith) (by linarith)), (add_one_add_le_exp u₂ (by linarith) hC'
      (two_mul_sq_exp_le (by linarith) hb) hlo₁).trans (exp_mul_mono (by linarith) (by linarith))⟩,
    by nlinarith, ?_⟩
  intro L _ G A t hAm hM hs hdisk hord δ Λ hδ hΛ
  have ht := hord.tight
  have use : ∀ {C : ℝ}, C ≤ C₁ + C₂ + C₄ + 1000 → C * (1 + b) ≤ Real.log G.s := fun h =>
    (mul_le_mul_of_nonneg_right h (by linarith)).trans hs
  have hs₀ : (0 : ℝ) < G.s := Nat.cast_pos.mpr G.s_pos
  have hs₁ : (1 : ℝ) ≤ G.s := by exact_mod_cast G.s_pos
  have hsize := A.sizes
  have hrm : (A.r : ℝ) ≤ A.m := by exact_mod_cast (by omega : A.r ≤ A.m)
  have hmm : (A.m : ℝ) ≤ m := by exact_mod_cast hAm
  have hscale : A.CorridorScale := ⟨hdisk.radius_ge, hord.pitch⟩
  have hcap₀ : (0 : ℝ) ≤ (A.r : ℝ) ^ p := by positivity
  have hcap' : ∀ (ξ : Choices A q ((A.r : ℝ) ^ p)) v i, ‖(ξ.1 v).P i‖ ≤ (A.m : ℝ) ^ p := fun ξ v i =>
    (ξ.2 v i).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hrm p)
  -- the operations for the restricted Hamiltonians and the fixed choices
  choose T Dg K Q₁ Q₂ hT hTc hQ₁ hQ₂ href' using
    fun (H : Interaction L q ρ₀ b) (ξ : Choices A q ((A.r : ℝ) ^ p)) =>
      h₁ H t hAm hM (use (by linarith)) hdisk hord ξ.1 ξ.2
  have href := fun H ξ e => (href' H ξ e).mono hδ
  have hsT : ∀ H ξ e, (T H ξ e).supp ⊆ A.band e.1 := fun H ξ e => (hT H ξ e).supp_T.subset
  have hsK : ∀ H ξ e, (K H ξ e).supp ⊆ A.band e.1 := fun H ξ e => (hT H ξ e).supp_κ.subset
  have hsS : ∀ H ξ e, SupportedOn (A.band e.1 \ A.corr e.1) (∑ j, Q₁ H ξ e j * Q₂ H ξ e j) := fun H ξ e =>
    SupportedOn.sum fun j _ => ((hQ₁ H ξ e j).2.mono (filter_subset _ _)).mul
      ((hQ₂ H ξ e j).2.mono (filter_subset _ _))
  let e₀ : Edg A.n → Tested (∅ : Finset (Vtx A.n)) := fun e => ⟨e, notMem_empty _, notMem_empty _⟩
  let T' : Interaction L q ρ₀ b → Choices A q ((A.r : ℝ) ^ p) → Edg A.n → Gate (Site L) q :=
    fun H ξ e => T (nearEdge (A := A) H e) (ξ.atEnds hcap₀ e) (e₀ e)
  let K' : Interaction L q ρ₀ b → Choices A q ((A.r : ℝ) ^ p) → Edg A.n → Gate (Site L) q :=
    fun H ξ e => K (nearEdge (A := A) H e) (ξ.atEnds hcap₀ e) (e₀ e)
  let P₁ : Interaction L q ρ₀ b → Choices A q ((A.r : ℝ) ^ p) → Edg A.n → Fin (termNumber q (m ^ 2)) →
      Op (Site L) q := fun H ξ e => Q₁ (nearEdge (A := A) H e) (ξ.atEnds hcap₀ e) (e₀ e)
  let P₂ : Interaction L q ρ₀ b → Choices A q ((A.r : ℝ) ^ p) → Edg A.n → Fin (termNumber q (m ^ 2)) →
      Op (Site L) q := fun H ξ e => Q₂ (nearEdge (A := A) H e) (ξ.atEnds hcap₀ e) (e₀ e)
  have hagree : ∀ (exc : Finset (Vtx A.n)) (ξ : Choices A q ((A.r : ℝ) ^ p)) (e : Tested exc),
      Agree {e.1.1, tip e.1} ∅ exc (ξ.atEnds hcap₀ e.1).1 ξ.1 := fun exc ξ e => by
    refine ⟨fun v _ => notMem_empty v, fun v hv => ?_, fun v hv => ?_⟩
    · rcases mem_insert.mp hv with rfl | hv
      · exact e.2.1
      · rw [mem_singleton.mp hv]; exact e.2.2
    · have hv' : v = e.1.1 ∨ v = tip e.1 := by simpa using hv
      exact (atEnds_apply hv').symm
  -- the pass
  have hexp : max 2 (max p (p + 4)) + 2 = p + 6 := by omega
  have hTr : ∀ H exc (ξ : Choices A q ((A.r : ℝ) ^ p)) (e : Tested exc),
      Moves (frame (fun e : Tested exc => t.cu H exc ξ.1 e.1) (fun e => (T' H ξ e.1).op)
        (t.cRO H exc ξ.1) fun e : Tested exc => t.cRin H exc ξ.1 e.1) (A.band e.1) (A.corrCone exc e.1)
          Λ := by
    intro H exc ξ e
    have h7 := h₄ (H := H) t hM (use (by linarith)) (exc := exc) (ξ := ξ.1) (fun v _ i => hcap' ξ v i)
      (fun e : Tested exc => (t.corridor_ratios H ξ.1 e.2.1 e.2.2).1.mono (t.lineZone_subset_band _ e.1))
      (fun e => (t.corridor_ratios H ξ.1 e.2.1 e.2.2).2.1)
      (T := fun e : Tested exc => T' H ξ e.1) (fun e => hsT _ _ (e₀ e.1))
      (fun e => hTc _ _ (e₀ e.1)) (cRO_mul_cRin t H exc _) e
    rw [hexp] at h7
    exact h7.mono Subset.rfl Subset.rfl hΛ
  let F : ∀ (H : Interaction L q ρ₀ b) exc (ξ : Choices A q ((A.r : ℝ) ^ p)),
      CorridorData t H exc ξ.1 δ Λ := fun H exc ξ =>
    { T := fun e => T' H ξ e.1
      K := fun e => K' H ξ e.1
      S := fun e => ∑ j, P₁ H ξ e.1 j * P₂ H ξ e.1 j
      supp_T := fun e => hsT _ _ (e₀ e.1)
      supp_K := fun e => hsK _ _ (e₀ e.1)
      supp_S := fun e => hsS _ _ (e₀ e.1)
      linked := fun e => corridor_linked (hagree exc ξ e) (nearEdge_term H e.1) t (e₀ e.1).2 e.2
        (hT (nearEdge (A := A) H e.1) (ξ.atEnds hcap₀ e.1) (e₀ e.1))
      order_le := fun e => (href (nearEdge (A := A) H e.1) (ξ.atEnds hcap₀ e.1) (e₀ e.1)).order_le
      le_order := fun e => (href (nearEdge (A := A) H e.1) (ξ.atEnds hcap₀ e.1) (e₀ e.1)).le_order
      transport := hTr H exc ξ }
  -- idempotence and congruence of the local data
  have hends : ∀ (ξ : Choices A q ((A.r : ℝ) ^ p)) (e : Edg A.n),
      (ξ.atEnds hcap₀ e).atEnds hcap₀ e = ξ.atEnds hcap₀ e := fun ξ e => Subtype.ext (atEnds_atEnds e ξ.1)
  have hT' : ∀ H ξ e, T' (nearEdge (A := A) H e) (ξ.atEnds hcap₀ e) e = T' H ξ e := fun H ξ e => by
    change T (nearEdge (A := A) (nearEdge (A := A) H e) e) ((ξ.atEnds hcap₀ e).atEnds hcap₀ e) (e₀ e) = _
    rw [nearEdge_nearEdge, hends]
  -- the insides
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
  have hexp1 : 2 * Real.exp (-((G.s : ℝ) ^ (1 / 5 : ℝ))) ≤ Real.exp (-(G.s : ℝ) ^ (1 / 8 : ℝ)) := by
    have e1 : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log two_pos).symm
    have h7 := Real.log_two_lt_d9
    rw [e1, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hexp2 : Real.exp (-(G.s : ℝ) ^ (1 / 8 : ℝ)) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have := Real.add_one_le_exp ((G.s : ℝ) ^ (1 / 8 : ℝ))
    linarith
  have hfresh : ∀ H exc ξ e, (F H exc ξ).pass.Fresh e ∅ ∅ (Real.exp (-(G.s : ℝ) ^ (1 / 8 : ℝ))) := by
    intro H exc ξ e
    have h7 := h₂ (nearEdge (A := A) H e.1) t (exc := ∅) hM (use (by linarith)) ht hscale
      (hT (nearEdge (A := A) H e.1) (ξ.atEnds hcap₀ e.1) (e₀ e.1))
      (P := (F (nearEdge (A := A) H e.1) ∅ (ξ.atEnds hcap₀ e.1)).pass) rfl rfl
      (congrArg Gate.op (hT' H ξ e.1)) (congrFun (t.corridorCuts_Rin _ ∅ _) _).symm
    have h8 : (F H exc ξ).pass.Fresh e ∅ ∅ (2 * Real.exp (-((G.s : ℝ) ^ (1 / 5 : ℝ)))) :=
      fresh_transfer h7 (cRin_eq (hagree exc ξ e) (nearEdge_term H e.1) t) rfl rfl
        (congrArg Gate.op (hT' H ξ e.1).symm)
    exact h8.mono hexp1 hexp2
  -- the bounds
  have hKb : ∀ H ξ e, ‖(K H ξ e).op‖ ≤ BK ∧ ‖(K H ξ e).op⁻¹‖ ≤ BK := fun H ξ e => by
    have h7 : 2 * Real.exp (κ * (1 + b) * A.m) ≤ BK := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmm (by positivity))) zero_le_two
    rw [LinkedCutAux.inv_op_eq]
    exact ⟨(hT H ξ e).norm_κ.trans h7, (hT H ξ e).norm_κ_inv.trans h7⟩
  have hbounds : ∀ H exc ξ, PassBounds (F H exc ξ).pass (2 * BK ^ 2 + 1 + lo⁻¹) := fun H exc ξ =>
    (F H exc ξ).passBounds hBK1 (fun e => (hKb (nearEdge (A := A) H e.1) (ξ.atEnds hcap₀ e.1) (e₀ e.1)).1)
      (fun e => (hKb (nearEdge (A := A) H e.1) (ξ.atEnds hcap₀ e.1) (e₀ e.1)).2)
      (fun e => href (nearEdge (A := A) H e.1) (ξ.atEnds hcap₀ e.1) (e₀ e.1)) hBB
  have hge : ∀ {X : Op (Site L) q}, (lo : ℂ) • (1 : Op (Site L) q) ≤ X →
      (((2 * BK ^ 2 + 1 + lo⁻¹)⁻¹ : ℝ) : ℂ) • (1 : Op (Site L) q) ≤ X := fun h =>
    (OrderOnSpins.smul_mono_left PosSemidef.one hloB).trans h
  refine ⟨F, P₁, P₂, hfresh, hbounds, fun H ξ e j => ?_, fun H ξ e j => ?_, fun H exc ξ e => rfl, ?_⟩
  · have h7 := hQ₁ (nearEdge (A := A) H e) (ξ.atEnds hcap₀ e) (e₀ e) j
    exact ⟨hge h7.1, h7.2⟩
  · have h7 := hQ₂ (nearEdge (A := A) H e) (ξ.atEnds hcap₀ e) (e₀ e) j
    exact ⟨hge h7.1, h7.2⟩
  · intro H H' exc exc' ξ ξ' e h h' h7 h8 h9
    have h10 : nearEdge (A := A) H e = nearEdge H' e := nearEdge_congr h7
    have h11 : ξ.atEnds hcap₀ e = ξ'.atEnds hcap₀ e := Subtype.ext (atEnds_congr h8 h9)
    refine ⟨?_, ?_, ?_, ?_⟩
    · change T (nearEdge (A := A) H e) (ξ.atEnds hcap₀ e) (e₀ e) =
        T (nearEdge (A := A) H' e) (ξ'.atEnds hcap₀ e) (e₀ e)
      rw [h10, h11]
    · change K (nearEdge (A := A) H e) (ξ.atEnds hcap₀ e) (e₀ e) =
        K (nearEdge (A := A) H' e) (ξ'.atEnds hcap₀ e) (e₀ e)
      rw [h10, h11]
    · change Q₁ (nearEdge (A := A) H e) (ξ.atEnds hcap₀ e) (e₀ e) =
        Q₁ (nearEdge (A := A) H' e) (ξ'.atEnds hcap₀ e) (e₀ e)
      rw [h10, h11]
    · change Q₂ (nearEdge (A := A) H e) (ξ.atEnds hcap₀ e) (e₀ e) =
        Q₂ (nearEdge (A := A) H' e) (ξ'.atEnds hcap₀ e) (e₀ e)
      rw [h10, h11]

/-- **The second pass for all Hamiltonians on one mesh, with uniform bounds and local data.** The gates and
the factors of the references at the edge `e` depend only on the terms contained in `edgeSet A e` and on the
replacements at the two ends of `e`. All bounds depend only on the pitch `m`, on `b` and on the range. -/
theorem exists_uniformSecondPass (ρ₀ q : ℕ) [NeZero q] (hq : 2 ≤ q) (Cs a p : ℕ) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ (m : ℕ) (b : ℝ), 0 ≤ b → ∃ (N₂ : ℕ) (B : ℝ), 1 ≤ B ∧
      ∀ {L : ℕ} [NeZero L] {G : Scales L ρ₀} {A : MeshData G} (t : SeamScales A), A.m ≤ m → G.M = 10000 →
        C₀ * (1 + b) ≤ Real.log G.s → A.DiskScale → t.OrderScales 1 b Cs →
          ∀ {δ Λ : ℝ}, 1 / (A.m : ℝ) ^ a ≤ δ → (A.m : ℝ) ^ (p + 6) ≤ Λ →
            ∃ (F : ∀ (H : Interaction L q ρ₀ b) exc (ξ : Choices A q ((A.r : ℝ) ^ p)),
                CorridorData t H exc ξ.1 δ Λ)
              (P₁ P₂ : Interaction L q ρ₀ b → Choices A q ((A.r : ℝ) ^ p) → Edg A.n → Fin N₂ →
                Op (Site L) q),
              (∀ H exc ξ e, (F H exc ξ).pass.Fresh e ∅ ∅ (Real.exp (-(G.s : ℝ) ^ (1 / 8 : ℝ)))) ∧
              (∀ H exc ξ, PassBounds (F H exc ξ).pass B) ∧
              (∀ H ξ e j, ((B⁻¹ : ℝ) : ℂ) • (1 : Op (Site L) q) ≤ P₁ H ξ e j ∧
                SupportedOn {x ∈ A.band e \ A.corr e | A.sq x = side1 e} (P₁ H ξ e j)) ∧
              (∀ H ξ e j, ((B⁻¹ : ℝ) : ℂ) • (1 : Op (Site L) q) ≤ P₂ H ξ e j ∧
                SupportedOn {x ∈ A.band e \ A.corr e | A.sq x = side2 e} (P₂ H ξ e j)) ∧
              (∀ H exc ξ e, (F H exc ξ).S e = ∑ j, P₁ H ξ e.1 j * P₂ H ξ e.1 j) ∧
              ∀ H H' exc exc' ξ ξ' (e : Edg A.n) (h : e.1 ∉ exc ∧ tip e ∉ exc)
                (h' : e.1 ∉ exc' ∧ tip e ∉ exc'), (∀ Z ⊆ edgeSet A e, H.term Z = H'.term Z) →
                  ξ.1 e.1 = ξ'.1 e.1 → ξ.1 (tip e) = ξ'.1 (tip e) →
                    (F H exc ξ).T ⟨e, h⟩ = (F H' exc' ξ').T ⟨e, h'⟩ ∧
                    (F H exc ξ).K ⟨e, h⟩ = (F H' exc' ξ').K ⟨e, h'⟩ ∧
                      P₁ H ξ e = P₁ H' ξ' e ∧ P₂ H ξ e = P₂ H' ξ' e := by
  obtain ⟨C₀, C', h₁, -, h⟩ := exists_uniformSecondPass_sized ρ₀ q hq Cs a p
  refine ⟨C₀, h₁, fun m b hb => ?_⟩
  obtain ⟨N, B, -, h⟩ := h m b hb
  exact ⟨N, B, h⟩

end LocalExpectations.UniformSecondPass
