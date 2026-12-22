import GibbsDepth.LinkedAmplitudeAux
import GibbsDepth.SeamAmplitude
import GibbsDepth.Assembly
import GibbsDepth.EntropyBound

/-!
# Proposition 10 for the cuts of an amplitude

An amplitude `(∏ U_a)† S(0) ∏ V_a` is given by a schedule, a unitary left rule `L`, a right rule `R` and
operators `k` for the atoms, see `RegularAmplitude.lean`. This file proves Proposition 10 for a cut of such an
amplitude around a region `N`, and for several disjoint cuts at once in the form of `CutPass`. The remaining
hypotheses are supports, bounds for the errors of regular forms, costs, and locality data for the terms across
the edges of the narrow band.

**The data of a cut.**
* `CutRegions L R k C₀`: the supports. The anchors in `C₀` cross the boundary of the inside `N`. There are a
  narrow band `P₀` and a wide band `P` around the cut, and a region `W` for everything near the cut. The
  anchors in `Cout` and `Cinn` cross the outer edges of `P`. The atoms in `X` cross the edges of `P₀`, and
  they are not deleted.
* `AmpCut L R k C₀`: in addition regular forms `Z e^{-K/2} E`, Eq. (249), for the two sides of the isolated
  wide band and for the whole inside, see `RegularForm`. If the left rule consists of restricted evolutions,
  such forms always exist: `AmpCut.ofPatchwork`, and `AmpCut.ofSeams` for amplitudes with seams.
* The ratios enter through the lists `GateRule.ratioList` of their gates: `CutRegions.gates` for the ratio at
  the central cut, `CutRegions.edgeGates` for the ratio at the outer edges of `P`, and `CutRegions.allGates`
  for the product of the two.

**The estimates.**
* `AmpCut.Bounds D ε Λ Λ' T`: the errors of the regular forms after the similarities by these lists, the costs
  of the ratios, and the norm of the band. `AmpCut.bounds_of_close` is a version with uniform hypotheses.
* `CutRegions.Quiet D e T`: the locality estimates for the atoms in `X`, with the error `e c` for the atom
  `c`. On the torus they follow from Lemma 17, `CutRegions.quiet_of_lines`, with the data `CoreHam.QuietData`
  for every atom.

**One cut.**
* `CutRegions.exact` is Eq. (251), and `AmpCut.factor` is Eq. (297).
* `AmpCut.linkedCut`: the cut in the form of `LinkedCut.lean`.
* `AmpCut.exists_linked`: Proposition 10. The error is `linkedErr ε Λ Λ' T`. The versions on the torus are
  `AmpCut.exists_linked_of_lines` and `AmpCut.exists_linked_of_atoms`.
* `AmpCut.norm_m_le`: Lemma 15 for the density `m` of the inside.

**Several cuts**, `CutFamily L R k C₀`. The insides and the neighborhoods of the cuts are disjoint. The data
and the estimates of each cut belong to the full operators `k`, so the other cuts do not enter the hypotheses.
* `CutFamily.exact`: `(∏ u i) L = R_O (∏ R_in i) ∏ g i`.
* `CutFamily.linkedCut`: the data of the cut `i` for the amplitude after all cuts. Only the exterior amplitude
  differs from the data for the cut `i` alone. `CutFamily.exists_linked` and
  `CutFamily.exists_linked_of_atoms`: Proposition 10 for all cuts.
* `CutFamily.pass`: the structure `CutPass`. The references, the relative orders, the cones, the colors and
  the transport remain as hypotheses. `CutFamily.order` gives the orders from a comparison with the outside
  weights, and `CutFamily.transport_of_costs` gives the transport from the cones and the costs of a list of
  gates.
* `CutFamily.fresh`: the insertion of the inside of a cut, `CutPass.Fresh`.

**Typical use.** For the oriented amplitude `G.tiltAmp H` of Lemma 13 take `AmpCut.ofPatchwork` with the
patchwork `G.work H`. Then `OrientedBase.exists_closeAfter` bounds the errors, and `CoreHam.QuietData.ofTame`
gives the data for the crossing terms. For an amplitude with seams take `AmpCut.ofSeams`,
`RegularForm.closeAfter_ofSeams` and `CoreHam.QuietData.ofTameList`. There the fields of the opened disks are
large terms.
-/

noncomputable section
open Matrix Finset CkgGap
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace GibbsDepth

open Schedule Assembly
open OrientedBase (amp_eq_keep_mul_keep)

/-! ### Tools -/

namespace LinkedAmplitude

section Rules
variable {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι] {q : ℕ} {σ : Schedule V ι}
  {L R : GateRule σ q} {k k' : σ.Ops q} {C C' : Finset ι}

/-- The gates of a ratio act in the zone. -/
theorem supp_subset_of_mem_ratioList {g : Gate V q} (hg : g ∈ R.ratioList k' k C) : g.supp ⊆ R.zone C := by
  obtain ⟨a, ha, h, -⟩ := GateRule.of_mem_ratioList (c' := fun a => (R.gate k' a).size)
    (c := fun a => (R.gate k a).size) (fun a _ => Gate.costLE_size _) (fun a _ => Gate.costLE_size _) hg
  exact h.trans (Layout.region_subset_zone ha)

/-- If the anchors have nonempty supports, cuts with zones in disjoint sets reach different anchors. -/
theorem reach_ne (hne : ∀ a ∈ σ.order, (σ.S a).Nonempty) {Z Z' : Finset V} (hZ : Disjoint Z Z')
    (hC : R.zone C ⊆ Z) (hC' : R.zone C' ⊆ Z') : ∀ a ∈ R.reach C, a ∉ R.reach C' :=
  Layout.notMem_reach_of_disjoint (fun a ha => (hne a ha).mono (R.subset ha)) (hZ.mono hC hC')

/-- An amplitude is invertible. -/
theorem isUnit_amp (hL : L.IsUnitary) (R : GateRule σ q) (k : σ.Ops q) : IsUnit (L.amp R k) :=
  LinkedCutAux.isUnit_op (GateRule.ampGate hL R k univ fun _ _ _ => subset_univ _)

omit [Fintype V] [DecidableEq V] in
theorem cut_ne_zero {c : ι} (h : k.cut C c ≠ 0) : c ∉ C ∧ k c ≠ 0 := by
  have h1 : c ∉ C := fun h1 => h (Ops.cut_of_mem h1)
  rw [Ops.cut_of_notMem h1] at h
  exact ⟨h1, h⟩

end Rules

section Operators
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- The product of two regular amplitudes on disjoint sets. -/
theorem mul_regular {X Y : Finset V} (hXY : Disjoint X Y) {Z₁ Z₂ K₁ K₂ E₁ E₂ : Op V q}
    (hZ₂ : SupportedOn Y Z₂) (hK₁ : SupportedOn X K₁) (hK₂ : SupportedOn Y K₂) (hE₁ : SupportedOn X E₁) :
    Z₁ * gibbsRoot K₁ * E₁ * (Z₂ * gibbsRoot K₂ * E₂) = Z₁ * Z₂ * gibbsRoot (K₁ + K₂) * (E₁ * E₂) := by
  have hS₁ : SupportedOn X (gibbsRoot K₁) := (hK₁.smul _).exp
  have hS₂ : SupportedOn Y (gibbsRoot K₂) := (hK₂.smul _).exp
  rw [Restoration.gibbsRoot_add (hK₁.commute hK₂ hXY)]
  have h1 := (hS₁.mul hE₁).mul_comm hZ₂ hXY
  have h2 := hE₁.mul_comm hS₂ hXY
  calc Z₁ * gibbsRoot K₁ * E₁ * (Z₂ * gibbsRoot K₂ * E₂)
      = Z₁ * (gibbsRoot K₁ * E₁ * Z₂) * gibbsRoot K₂ * E₂ := by simp only [Matrix.mul_assoc]
    _ = Z₁ * Z₂ * gibbsRoot K₁ * (E₁ * gibbsRoot K₂) * E₂ := by rw [h1]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [h2]; simp only [Matrix.mul_assoc]

theorem sim_zero (A : Gate V q) : A.sim (0 : Op V q) = 0 := by
  rw [Gate.sim, Matrix.mul_zero, Matrix.zero_mul]

theorem evoQuiet_zero (H : Op V q) (A : Gate V q) {ε : ℝ} (hε : 0 ≤ ε) (T : ℝ) : EvoQuiet H A ε T 0 := by
  intro s _
  rw [evo_map_zero, sim_zero, sub_zero, norm_zero]; exact hε

theorem evoLocal_zero (H : Op V q) (A : Gate V q) (Z : Finset V) {ε : ℝ} (hε : 0 ≤ ε) (T : ℝ) :
    EvoLocal H A Z ε T 0 := by
  intro s _
  refine ⟨0, isHermitian_zero, supportedOn_zero _, ?_, evoQuiet_zero H A hε T⟩
  rw [evo_map_zero, sub_zero, norm_zero]; exact hε

/-- Relative changes multiply after a similarity. -/
theorem norm_sim_mul_sub_one_le (A : Gate V q) {M N : Op V q} {a b : ℝ} (hM : ‖A.sim (M - 1)‖ ≤ a)
    (hN : ‖A.sim (N - 1)‖ ≤ b) : ‖A.sim (M * N - 1)‖ ≤ a * b + a + b := by
  have e1 : M * N - 1 = (M - 1) * (N - 1) + (M - 1) + (N - 1) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]; abel
  have e2 : A.sim ((M - 1) * (N - 1)) = A.sim (M - 1) * A.sim (N - 1) := by
    rw [Gate.sim, Gate.sim, Gate.sim]
    calc A.inv * ((M - 1) * (N - 1)) * A.op = A.inv * (M - 1) * 1 * (N - 1) * A.op := by
          rw [Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [← A.op_inv]; simp only [Matrix.mul_assoc]
  rw [e1, Gate.sim_add, Gate.sim_add, e2]
  have h0 := (norm_nonneg _).trans hM
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul hM hN (norm_nonneg _) h0)) hM)) hN)

/-- The similarity by a gate whose matrix is the product of a list. -/
theorem sim_eq_list {A : Gate V q} {N : List (Gate V q)} (h : A.op = gprod N) (D : Op V q) :
    A.sim D = ginv N * D * gprod N := Gate.sim_congr (A' := Gate.ofList N) h D

/-- An operator close to one has a small cost. -/
theorem norm_le_exp_of_sub_one {E : Op V q} {a : ℝ} (h : ‖E - 1‖ ≤ a) : ‖E‖ ≤ Real.exp a := by
  have h1 : E = (E - 1) + 1 := by abel
  rw [h1]
  exact (norm_add_le _ _).trans (by
    linarith [norm_unitary_le (one_mem (unitary (Op V q))), Real.add_one_le_exp a])

end Operators

end LinkedAmplitude

open LinkedAmplitude

/-! #### Sums of operators on the two sides of a cut -/

section TwoSided
variable {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι] {σ : Schedule V ι} {q : ℕ} (k : σ.Ops q)
  (A : Finset ι) (N Z : Finset V)

/-- The operators `k c`, `c ∈ A`, on the two sides of a cut around `N`. -/
def Schedule.Ops.twoSided (h : ∀ c ∈ A, k c ≠ 0 → σ.S c ⊆ Z ∧ (σ.S c ⊆ N ∨ Disjoint (σ.S c) N)) :
    TwoSided N Z q where
  out := ∑ c ∈ A with Disjoint (σ.S c) N, k c
  inn := ∑ c ∈ A with ¬ Disjoint (σ.S c) N, k c
  supp_out := Ops.supportedOn_sum fun c hc h0 => by
    obtain ⟨h1, h2⟩ := mem_filter.mp hc
    exact subset_sdiff.mpr ⟨(h c h1 h0).1, h2⟩
  supp_inn := Ops.supportedOn_sum fun c hc h0 => by
    obtain ⟨h1, h2⟩ := mem_filter.mp hc
    exact subset_inter (h c h1 h0).1 ((h c h1 h0).2.resolve_right h2)

variable {k A N Z} {h : ∀ c ∈ A, k c ≠ 0 → σ.S c ⊆ Z ∧ (σ.S c ⊆ N ∨ Disjoint (σ.S c) N)}

theorem Schedule.Ops.twoSided_sum : (k.twoSided A N Z h).sum = ∑ c ∈ A, k c :=
  sum_filter_add_sum_filter_not A (fun c => Disjoint (σ.S c) N) fun c => k c

theorem Schedule.Ops.twoSided_isHermitian : (k.twoSided A N Z h).IsHermitian :=
  ⟨k.sum_isHermitian _, k.sum_isHermitian _⟩

theorem Schedule.Ops.norm_twoSided_le :
    ‖(k.twoSided A N Z h).out‖ + ‖(k.twoSided A N Z h).inn‖ ≤ ∑ c ∈ A, ‖k c‖ := by
  rw [← sum_filter_add_sum_filter_not A (fun c => Disjoint (σ.S c) N) fun c => ‖k c‖]
  exact add_le_add (norm_sum_le _ _) (norm_sum_le _ _)

end TwoSided

/-! ### Regular forms -/

/-- **A regular form of an amplitude**, Eq. (249): `L = Z e^{-K/2} E`, where `Z` is unitary, `K` is the sum of
all atoms and `E` is invertible. All factors act in the region `X`. -/
structure RegularForm {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι] {σ : Schedule V ι} {q : ℕ}
    (L R : GateRule σ q) (k : σ.Ops q) (X : Finset V) where
  /-- The unitary on the left. -/
  Z : Op V q
  /-- The relative error on the right. -/
  E : Op V q
  /-- The inverse of the relative error. -/
  Einv : Op V q
  unitary_Z : Z ∈ unitary (Op V q)
  supp_Z : SupportedOn X Z
  supp_E : SupportedOn X E
  E_mul_Einv : E * Einv = 1
  /-- Eq. (249). -/
  eq : L.amp R k = Z * gibbsRoot k.K * E

namespace RegularForm
variable {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι] {q : ℕ}

section
variable {σ : Schedule V ι} {L R : GateRule σ q} {k k' : σ.Ops q} {X : Finset V}

/-- The relative error as a gate. -/
def gate (F : RegularForm L R k X) : Gate V q := Gate.ofMulEqOne X F.E F.Einv F.supp_E F.E_mul_Einv

/-- The same form for operators that agree at all atoms. -/
def congr (F : RegularForm L R k X) (h : ∀ a ∈ σ.atoms, k' a = k a) : RegularForm L R k' X where
  Z := F.Z
  E := F.E
  Einv := F.Einv
  unitary_Z := F.unitary_Z
  supp_Z := F.supp_Z
  supp_E := F.supp_E
  E_mul_Einv := F.E_mul_Einv
  eq := by
    have h1 : k'.K = k.K := sum_congr rfl h
    rw [GateRule.amp_congr_ops h, h1, F.eq]

/-- After the similarity by the gates of `N` all errors of the form are at most `ε`: the relative error, its
inverse, the unitary and its adjoint. -/
def CloseAfter (F : RegularForm L R k X) (N : List (Gate V q)) (ε : ℝ) : Prop :=
  ∀ Y ∈ [F.E, F.Einv, F.Z, F.Zᴴ], ‖ginv N * (Y - 1) * gprod N‖ ≤ ε

end

/-- **An amplitude with restricted evolutions on the left is regular**, for any right rule. Its errors are
those of the patchwork. -/
def ofPatchwork (P : Patchwork V q ι) (R : GateRule P.toSchedule q) (k : P.toSchedule.Ops q) {X : Finset V}
    (h : ∀ c ∈ P.atoms, k c ≠ 0 → P.S c ⊆ X) : RegularForm (P.rule rapid_A) R k X where
  Z := (P.withOps k).Z
  E := (P.withOps k).errorOf (R.gate k)
  Einv := (P.withOps k).errorOfInv (R.gate k)
  unitary_Z := (P.withOps k).Z_mem_unitary
  supp_Z := (Patchwork.supportedOn_errors (P := P.withOps k) h).1
  supp_E := (Patchwork.supportedOn_errorOf (P := P.withOps k) h R).1
  E_mul_Einv := (P.withOps k).errorOf_mul_errorOfInv _
  eq := (P.withOps k).amp_rule_eq R

/-- **An amplitude with seams is regular.** The bounds for its errors are in `closeAfter_ofSeams`. -/
def ofSeams {P : Patchwork V q ι} {T : P.toSchedule.Seams} {R₀ : GateRule P.toSchedule q} {k : T.full.Ops q}
    {X₀ X₁ X : Finset V} (h : T.Fits k X₀ X₁) (hX : ∀ c ∈ T.full.atoms, k c ≠ 0 → P.S c ⊆ X) :
    RegularForm (T.left (P.rule rapid_A)) (T.right R₀) k X where
  Z := P.fullZ T k
  E := P.fullE T R₀ k
  Einv := P.fullEinv T R₀ k
  unitary_Z := Patchwork.fullZ_mem_unitary
  supp_Z := (Patchwork.supportedOn_full (R₀ := R₀) hX).1
  supp_E := (Patchwork.supportedOn_full hX).2.1
  E_mul_Einv := Patchwork.fullE_mul_fullEinv
  eq := Patchwork.full_regular h

/-- **The errors of an amplitude with seams**, by `Patchwork.norm_full_errors_le`. Here `e₁` bounds the errors
of the patchwork of the seams after the similarity by `N`, and `e₂` bounds the errors of the base after the
similarities by the steps at the seams and by `N`. -/
theorem closeAfter_ofSeams {P : Patchwork V q ι} {T : P.toSchedule.Seams} {R₀ : GateRule P.toSchedule q}
    {k : T.full.Ops q} {X₀ X₁ X : Finset V} (h : T.Fits k X₀ X₁)
    (hX : ∀ c ∈ T.full.atoms, k c ≠ 0 → P.S c ⊆ X) {N : List (Gate V q)} {e₁ e₂ : ℝ}
    (h₁ : ∀ Y ∈ [(T.patch k).E, (T.patch k).Einv, (T.patch k).Eᴴ, (T.patch k).Einvᴴ, (T.patch k).Z,
      (T.patch k).Zᴴ], ‖ginv N * (Y - 1) * gprod N‖ ≤ e₁)
    (h₂ : ∀ s ∈ [(T.patch k).rightGates, (T.patch k).rightGatesAdj, (T.patch k).leftGates],
      ∀ Y ∈ [(P.withOps (T.base k)).errorOf (R₀.gate (T.base k)),
        (P.withOps (T.base k)).errorOfInv (R₀.gate (T.base k)),
        ((P.withOps (T.base k)).errorOf (R₀.gate (T.base k)))ᴴ,
        ((P.withOps (T.base k)).errorOfInv (R₀.gate (T.base k)))ᴴ,
        (P.withOps (T.base k)).Z, (P.withOps (T.base k)).Zᴴ],
      ‖ginv (s ++ N) * (Y - 1) * gprod (s ++ N)‖ ≤ e₂) :
    (ofSeams (R₀ := R₀) h hX).CloseAfter N ((1 + e₁) * (1 + e₂) - 1) := by
  have key := Patchwork.norm_full_errors_le h₁ h₂
  simp only [List.forall_mem_cons] at key
  obtain ⟨h3, h4, -, -, h5, h6, -⟩ := key
  exact List.forall_mem_cons.mpr ⟨h3, List.forall_mem_cons.mpr ⟨h4, List.forall_mem_cons.mpr ⟨h5,
    List.forall_mem_singleton.mpr h6⟩⟩⟩

end RegularForm

/-! ### The regions and the atoms near a cut -/

/-- **The regions and the atoms near a cut.** The amplitude has the left rule `L`, the right rule `R` and the
operators `k`. The central cut deletes the anchors in `C₀`, which cross the boundary of the inside `N`. Two
more cuts at the outer edges of the wide band `P` isolate the band. Atoms with zero operators do not matter.
-/
structure CutRegions {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι] {σ : Schedule V ι} {q : ℕ}
    (L R : GateRule σ q) (k : σ.Ops q) (C₀ : Finset ι) where
  /-- The inside of the cut. -/
  N : Finset V
  /-- The narrow band around the cut. -/
  P₀ : Finset V
  /-- The wide band around the cut. -/
  P : Finset V
  /-- A region for everything near the cut: the wide band and the zones of the three cuts. -/
  W : Finset V
  /-- The anchors across the outer edges of the wide band, off `N`. -/
  Cout : Finset ι
  /-- The anchors across the outer edges of the wide band, in `N`. -/
  Cinn : Finset ι
  /-- The atoms across the edges of the narrow band. They are not deleted. -/
  X : Finset ι
  narrow_subset : P₀ ⊆ P
  band_subset : P ⊆ W
  /-- Only anchors are deleted. -/
  root : Disjoint C₀ σ.root
  root_out : Disjoint Cout σ.root
  root_inn : Disjoint Cinn σ.root
  /-- After the central cut every atom lies on one side of the cut. -/
  side : ∀ c ∈ σ.atoms, c ∉ C₀ → k c ≠ 0 → σ.S c ⊆ N ∨ Disjoint (σ.S c) N
  /-- After all three cuts every atom lies in the wide band or misses it. -/
  band : ∀ c ∈ σ.atoms, c ∉ C₀ → c ∉ Cout → c ∉ Cinn → k c ≠ 0 → σ.S c ⊆ P ∨ Disjoint (σ.S c) P
  /-- The atoms of the wide band that are not in `X` lie in the narrow band or miss it. -/
  narrow : ∀ c ∈ σ.atoms, c ∉ C₀ → c ∉ Cout → c ∉ Cinn → c ∉ X → k c ≠ 0 → σ.S c ⊆ P →
    σ.S c ⊆ P₀ ∨ Disjoint (σ.S c) P₀
  /-- The zone of the central cut for the left rule. -/
  zone_left : L.zone C₀ ⊆ W
  /-- The zone of the central cut for the right rule. It lies in the narrow band. -/
  zone_right : R.zone C₀ ⊆ P₀
  /-- The zones of the outer cut off `N`. For the right rule it misses the narrow band. -/
  zone_left_out : L.zone Cout ⊆ W \ N
  zone_right_out : R.zone Cout ⊆ W \ (P₀ ∪ N)
  /-- The zones of the outer cut in `N`. They miss the narrow band. -/
  zone_left_inn : L.zone Cinn ⊆ (W ∩ N) \ P₀
  zone_right_inn : R.zone Cinn ⊆ (W ∩ N) \ P₀
  /-- The two outer cuts reach different anchors. This follows from the zones if the anchors have nonempty
  supports, see `LinkedAmplitude.reach_ne`. -/
  reach_left : ∀ a ∈ L.reach Cout, a ∉ L.reach Cinn
  reach_right : ∀ a ∈ R.reach Cout, a ∉ R.reach Cinn

namespace CutRegions
variable {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι] {σ : Schedule V ι} {q : ℕ}
  {L R : GateRule σ q} {k : σ.Ops q} {C₀ : Finset ι} (D : CutRegions L R k C₀)

/-- The atom `c` is not deleted by the three cuts. -/
def Kept (c : ι) : Prop := c ∉ C₀ ∧ c ∉ D.Cout ∧ c ∉ D.Cinn

instance : DecidablePred D.Kept := fun c => by unfold Kept; infer_instance

/-! #### The pieces -/

/-- The atoms inside the cut. -/
def inner : σ.Ops q := k.keep fun c => c ∉ C₀ ∧ ¬ Disjoint (σ.S c) D.N

/-- The atoms outside the cut. -/
def outer : σ.Ops q := k.keep fun c => c ∉ C₀ ∧ Disjoint (σ.S c) D.N

/-- The isolated wide band, outside the cut. -/
def bandOut : σ.Ops q := k.keep fun c => D.Kept c ∧ ¬ Disjoint (σ.S c) D.P ∧ Disjoint (σ.S c) D.N

/-- The isolated wide band, inside the cut. -/
def bandInn : σ.Ops q := k.keep fun c => D.Kept c ∧ ¬ Disjoint (σ.S c) D.P ∧ ¬ Disjoint (σ.S c) D.N

/-- The exterior of the wide band, outside the cut. -/
def farOut : σ.Ops q := k.keep fun c => D.Kept c ∧ Disjoint (σ.S c) D.P ∧ Disjoint (σ.S c) D.N

/-- The exterior of the wide band, inside the cut. -/
def farInn : σ.Ops q := k.keep fun c => D.Kept c ∧ Disjoint (σ.S c) D.P ∧ ¬ Disjoint (σ.S c) D.N

/-- The atoms of the isolated wide band. -/
def bandAtoms : Finset ι := {c ∈ σ.atoms | D.Kept c ∧ ¬ Disjoint (σ.S c) D.P}

/-- The atoms of the band across the edges of the narrow band. -/
def crossing : Finset ι := {c ∈ D.bandAtoms | c ∈ D.X}

/-- The other atoms of the band. -/
def openAtoms : Finset ι := {c ∈ D.bandAtoms | c ∉ D.X}

/-- The Hamiltonian of the band with the cut and the edges of the narrow band open. -/
def openHam : Op V q := ∑ c ∈ D.openAtoms, k c

/-! #### The lists of gates of the ratios -/

/-- The gates of the ratio at the central cut. -/
def gates (_ : CutRegions L R k C₀) : List (Gate V q) := R.ratioList (k.cut C₀) k C₀

/-- The gates of the ratio at the outer edges of the band, off `N`. -/
def gatesOut : List (Gate V q) := R.ratioList ((k.cut C₀).cut D.Cout) (k.cut C₀) D.Cout

/-- The gates of the ratio at the outer edges of the band, in `N`. -/
def gatesInn : List (Gate V q) := R.ratioList ((k.cut C₀).cut D.Cinn) (k.cut C₀) D.Cinn

/-- The gates of the ratio at the outer edges of the band. -/
def edgeGates : List (Gate V q) := D.gatesOut ++ D.gatesInn

/-- The gates of all ratios, first those at the outer edges and then those at the central cut. -/
def allGates : List (Gate V q) := D.edgeGates ++ D.gates

theorem gates_sublist : D.gates.Sublist D.allGates := List.sublist_append_right _ _
theorem edgeGates_sublist : D.edgeGates.Sublist D.allGates := List.sublist_append_left _ _

theorem gprod_gates : gprod D.gates = R.ratio (k.cut C₀) k ∧ ginv D.gates = R.ratio k (k.cut C₀) :=
  GateRule.gprod_ratioList fun _ h => Ops.cut_of_notMem h

theorem gprod_gatesOut : gprod D.gatesOut = R.ratio ((k.cut C₀).cut D.Cout) (k.cut C₀) :=
  (GateRule.gprod_ratioList fun _ h => Ops.cut_of_notMem h).1

theorem gprod_gatesInn : gprod D.gatesInn = R.ratio ((k.cut C₀).cut D.Cinn) (k.cut C₀) :=
  (GateRule.gprod_ratioList fun _ h => Ops.cut_of_notMem h).1

theorem supp_gates {g : Gate V q} (hg : g ∈ D.gates) : g.supp ⊆ D.P₀ :=
  (supp_subset_of_mem_ratioList hg).trans D.zone_right

theorem supp_gatesOut {g : Gate V q} (hg : g ∈ D.gatesOut) : g.supp ⊆ (D.W \ D.P₀) \ D.N := by
  refine (supp_subset_of_mem_ratioList hg).trans (D.zone_right_out.trans fun x hx => ?_)
  simp only [mem_sdiff, mem_union, not_or] at hx ⊢
  exact ⟨⟨hx.1, hx.2.1⟩, hx.2.2⟩

theorem supp_gatesInn {g : Gate V q} (hg : g ∈ D.gatesInn) : g.supp ⊆ (D.W \ D.P₀) ∩ D.N := by
  refine (supp_subset_of_mem_ratioList hg).trans (D.zone_right_inn.trans fun x hx => ?_)
  simp only [mem_sdiff, mem_inter] at hx ⊢
  exact ⟨⟨hx.1.1, hx.2⟩, hx.1.2⟩

/-- A region that misses the three zones misses all gates. This is the field `miss` of `CoreHam.QuietData`. -/
theorem miss_of_zones {E : Finset V} (h₀ : Disjoint (R.zone C₀) E) (ho : Disjoint (R.zone D.Cout) E)
    (hi : Disjoint (R.zone D.Cinn) E) : ∀ g ∈ D.allGates, Disjoint g.supp E := fun g hg => by
  rcases List.mem_append.mp hg with hg | hg
  · rcases List.mem_append.mp hg with hg | hg
    · exact ho.mono_left (supp_subset_of_mem_ratioList hg)
    · exact hi.mono_left (supp_subset_of_mem_ratioList hg)
  · exact h₀.mono_left (supp_subset_of_mem_ratioList hg)

/-! #### The supports of the pieces -/

theorem mem_bandAtoms {c : ι} : c ∈ D.bandAtoms ↔ c ∈ σ.atoms ∧ D.Kept c ∧ ¬ Disjoint (σ.S c) D.P := by
  rw [bandAtoms, mem_filter]

theorem band_supp {c : ι} (hc : c ∈ D.bandAtoms) (h0 : k c ≠ 0) :
    σ.S c ⊆ D.P ∧ (σ.S c ⊆ D.N ∨ Disjoint (σ.S c) D.N) := by
  obtain ⟨h1, ⟨h2, h3, h4⟩, h5⟩ := D.mem_bandAtoms.mp hc
  exact ⟨(D.band c h1 h2 h3 h4 h0).resolve_right h5, D.side c h1 h2 h0⟩

theorem open_supp {c : ι} (hc : c ∈ D.openAtoms) (h0 : k c ≠ 0) :
    σ.S c ⊆ D.P₀ ∨ Disjoint (σ.S c) D.P₀ := by
  obtain ⟨h1, h2⟩ := mem_filter.mp hc
  obtain ⟨h3, ⟨h4, h5, h6⟩, -⟩ := D.mem_bandAtoms.mp h1
  exact D.narrow c h3 h4 h5 h6 h2 h0 (D.band_supp h1 h0).1

theorem inner_supp : ∀ c ∈ σ.atoms, D.inner c ≠ 0 → σ.S c ⊆ D.N := fun c hc h0 => by
  by_cases h1 : c ∉ C₀ ∧ ¬ Disjoint (σ.S c) D.N
  · rw [inner, Ops.keep_of_pos (A := fun c => c ∉ C₀ ∧ ¬ Disjoint (σ.S c) D.N) h1] at h0
    exact (D.side c hc h1.1 h0).resolve_right h1.2
  · exact absurd (Ops.keep_of_neg (A := fun c => c ∉ C₀ ∧ ¬ Disjoint (σ.S c) D.N) h1) h0

theorem bandOut_supp : ∀ c ∈ σ.atoms, D.bandOut c ≠ 0 → σ.S c ⊆ D.P \ D.N := fun c hc h0 => by
  by_cases h1 : D.Kept c ∧ ¬ Disjoint (σ.S c) D.P ∧ Disjoint (σ.S c) D.N
  · rw [bandOut, Ops.keep_of_pos (A := fun c => D.Kept c ∧ ¬ Disjoint (σ.S c) D.P ∧ Disjoint (σ.S c) D.N)
      h1] at h0
    exact subset_sdiff.mpr ⟨(D.band_supp (D.mem_bandAtoms.mpr ⟨hc, h1.1, h1.2.1⟩) h0).1, h1.2.2⟩
  · exact absurd (Ops.keep_of_neg (A := fun c => D.Kept c ∧ ¬ Disjoint (σ.S c) D.P ∧ Disjoint (σ.S c) D.N)
      h1) h0

theorem bandInn_supp : ∀ c ∈ σ.atoms, D.bandInn c ≠ 0 → σ.S c ⊆ D.P ∩ D.N := fun c hc h0 => by
  by_cases h1 : D.Kept c ∧ ¬ Disjoint (σ.S c) D.P ∧ ¬ Disjoint (σ.S c) D.N
  · rw [bandInn, Ops.keep_of_pos (A := fun c => D.Kept c ∧ ¬ Disjoint (σ.S c) D.P ∧ ¬ Disjoint (σ.S c) D.N)
      h1] at h0
    have h2 := D.band_supp (D.mem_bandAtoms.mpr ⟨hc, h1.1, h1.2.1⟩) h0
    exact subset_inter h2.1 (h2.2.resolve_right h1.2.2)
  · exact absurd (Ops.keep_of_neg (A := fun c => D.Kept c ∧ ¬ Disjoint (σ.S c) D.P ∧ ¬ Disjoint (σ.S c) D.N)
      h1) h0

/-! #### The three parts of the Hamiltonian of the band -/

/-- The narrow band. -/
def narrowHam : TwoSided D.N D.P₀ q := k.twoSided {c ∈ D.openAtoms | ¬ Disjoint (σ.S c) D.P₀} D.N D.P₀
  fun c hc h0 => by
    obtain ⟨h1, h2⟩ := mem_filter.mp hc
    exact ⟨(D.open_supp h1 h0).resolve_right h2, (D.band_supp (mem_filter.mp h1).1 h0).2⟩

/-- The rest of the wide band. -/
def restHam : TwoSided D.N (D.P \ D.P₀) q := k.twoSided {c ∈ D.openAtoms | Disjoint (σ.S c) D.P₀} D.N
  (D.P \ D.P₀) fun c hc h0 => by
    obtain ⟨h1, h2⟩ := mem_filter.mp hc
    have h3 := D.band_supp (mem_filter.mp h1).1 h0
    exact ⟨subset_sdiff.mpr ⟨h3.1, h2⟩, h3.2⟩

/-- The atoms across the edges of the narrow band. -/
def crossHam : TwoSided D.N D.P q := k.twoSided D.crossing D.N D.P fun _ hc h0 =>
  D.band_supp (mem_filter.mp hc).1 h0

theorem openHam_eq : D.narrowHam.sum + D.restHam.sum = D.openHam := by
  rw [narrowHam, restHam, Ops.twoSided_sum, Ops.twoSided_sum, add_comm, openHam]
  exact sum_filter_add_sum_filter_not D.openAtoms (fun c => Disjoint (σ.S c) D.P₀) fun c => k c

theorem bandHam_eq : D.narrowHam.sum + D.restHam.sum + D.crossHam.sum = ∑ c ∈ D.bandAtoms, k c := by
  rw [openHam_eq, crossHam, Ops.twoSided_sum, add_comm, openHam]
  exact sum_filter_add_sum_filter_not D.bandAtoms (fun c => c ∈ D.X) fun c => k c

/-- The Hamiltonian of the isolated band is the sum of those of its two sides. -/
theorem band_K : D.narrowHam.sum + D.restHam.sum + D.crossHam.sum = D.bandOut.K + D.bandInn.K := by
  have h1 : D.bandOut.K = ∑ c ∈ D.bandAtoms with Disjoint (σ.S c) D.N, k c := by
    rw [bandAtoms, filter_filter, sum_filter]
    exact sum_congr rfl fun c _ => if_congr (by tauto) rfl rfl
  have h2 : D.bandInn.K = ∑ c ∈ D.bandAtoms with ¬ Disjoint (σ.S c) D.N, k c := by
    rw [bandAtoms, filter_filter, sum_filter]
    exact sum_congr rfl fun c _ => if_congr (by tauto) rfl rfl
  rw [bandHam_eq, h1, h2]
  exact (sum_filter_add_sum_filter_not D.bandAtoms (fun c => Disjoint (σ.S c) D.N) fun c => k c).symm

theorem norm_band_le : ‖D.narrowHam.out‖ + ‖D.narrowHam.inn‖ + ‖D.restHam.out‖ + ‖D.restHam.inn‖ +
    ‖D.crossHam.out‖ + ‖D.crossHam.inn‖ ≤ ∑ c ∈ D.bandAtoms, ‖k c‖ := by
  have h1 : ‖D.narrowHam.out‖ + ‖D.narrowHam.inn‖ ≤ _ := Ops.norm_twoSided_le
  have h2 : ‖D.restHam.out‖ + ‖D.restHam.inn‖ ≤ _ := Ops.norm_twoSided_le
  have h3 : ‖D.crossHam.out‖ + ‖D.crossHam.inn‖ ≤ _ := Ops.norm_twoSided_le
  have h4 := sum_filter_add_sum_filter_not D.openAtoms (fun c => Disjoint (σ.S c) D.P₀) fun c => ‖k c‖
  have h5 := sum_filter_add_sum_filter_not D.bandAtoms (fun c => c ∈ D.X) fun c => ‖k c‖
  rw [crossing] at h3
  rw [openAtoms] at h1 h2 h4
  linarith

/-! #### The exact identities -/

/-- **The two factors after the central cut.** -/
theorem amp_cut : L.amp R (k.cut C₀) = L.amp R D.outer * L.amp R D.inner ∧
    SupportedOn D.Nᶜ (L.amp R D.outer) ∧ SupportedOn D.N (L.amp R D.inner) := by
  have h := amp_eq_keep_mul_keep (k := k.cut C₀) (A := fun c => Disjoint (σ.S c) D.N) (X := D.Nᶜ) (Y := D.N)
    L R disjoint_compl_left fun c hc h0 => by
      obtain ⟨h1, h2⟩ := cut_ne_zero h0
      by_cases h3 : Disjoint (σ.S c) D.N
      · exact Or.inl ⟨h3, subset_compl_iff_disjoint_right.mpr h3⟩
      · exact Or.inr ⟨h3, (D.side c hc h1 h2).resolve_right h3⟩
  rw [Ops.cut, Ops.keep_keep, Ops.keep_keep] at h
  exact h

/-- **Eq. (251)** for the central cut: `U_∂ L = (L_o M) G_∂`. -/
theorem exact (hL : L.IsUnitary) : L.ratio (k.cut C₀) k * L.amp R k =
    L.amp R D.outer * L.amp R D.inner * R.ratio (k.cut C₀) k := by
  rw [GateRule.exact_cut hL R k D.root, D.amp_cut.1]

/-- The supports of the two ratios at the central cut. The left one is unitary,
`GateRule.IsUnitary.ratio_mem`. -/
theorem supp_ratio : SupportedOn D.W (L.ratio (k.cut C₀) k) ∧ SupportedOn D.P₀ (R.ratio (k.cut C₀) k) :=
  ⟨(L.supportedOn_ratio_cut k C₀).1.mono D.zone_left, (R.supportedOn_ratio_cut k C₀).1.mono D.zone_right⟩

/-- The four pieces after all three cuts. -/
theorem amp_cut_cut : L.amp R ((k.cut C₀).cut (D.Cout ∪ D.Cinn)) =
      L.amp R D.bandOut * L.amp R D.bandInn * (L.amp R D.farOut * L.amp R D.farInn) ∧
    SupportedOn (D.Pᶜ \ D.N) (L.amp R D.farOut) ∧ SupportedOn (D.Pᶜ ∩ D.N) (L.amp R D.farInn) := by
  set k₁ := (k.cut C₀).cut (D.Cout ∪ D.Cinn) with hk₁
  have hs : ∀ c ∈ σ.atoms, k₁ c ≠ 0 → (σ.S c ⊆ D.P ∨ Disjoint (σ.S c) D.P) ∧
      (σ.S c ⊆ D.N ∨ Disjoint (σ.S c) D.N) := fun c hc h0 => by
    obtain ⟨h1, h2⟩ := cut_ne_zero h0
    obtain ⟨h3, h4⟩ := cut_ne_zero h2
    rw [mem_union, not_or] at h1
    exact ⟨D.band c hc h3 h1.1 h1.2 h4, D.side c hc h3 h4⟩
  -- the band and its exterior
  obtain ⟨e1, -, -⟩ := amp_eq_keep_mul_keep (k := k₁) (A := fun c => ¬ Disjoint (σ.S c) D.P) (X := D.P)
    (Y := D.Pᶜ) L R disjoint_compl_right fun c hc h0 => by
      by_cases h3 : Disjoint (σ.S c) D.P
      · exact Or.inr ⟨not_not.mpr h3, subset_compl_iff_disjoint_right.mpr h3⟩
      · exact Or.inl ⟨h3, (hs c hc h0).1.resolve_right h3⟩
  -- the two sides of the cut
  have two : ∀ (Q : ι → Prop) [DecidablePred Q] (Z : Finset V),
      (∀ c ∈ σ.atoms, k₁ c ≠ 0 → Q c → σ.S c ⊆ Z) →
      L.amp R (k₁.keep Q) = L.amp R ((k₁.keep Q).keep fun c => Disjoint (σ.S c) D.N) *
          L.amp R ((k₁.keep Q).keep fun c => ¬ Disjoint (σ.S c) D.N) ∧
        SupportedOn (Z \ D.N) (L.amp R ((k₁.keep Q).keep fun c => Disjoint (σ.S c) D.N)) ∧
        SupportedOn (Z ∩ D.N) (L.amp R ((k₁.keep Q).keep fun c => ¬ Disjoint (σ.S c) D.N)) := by
    intro Q _ Z hQ
    refine amp_eq_keep_mul_keep L R (disjoint_sdiff_inter Z D.N) fun c hc h0 => ?_
    have h1 : Q c := by_contra fun h1 => h0 (Ops.keep_of_neg h1)
    rw [Ops.keep_of_pos h1] at h0
    by_cases h3 : Disjoint (σ.S c) D.N
    · exact Or.inl ⟨h3, subset_sdiff.mpr ⟨hQ c hc h0 h1, h3⟩⟩
    · exact Or.inr ⟨h3, subset_inter (hQ c hc h0 h1) ((hs c hc h0).2.resolve_right h3)⟩
  have h1 := two (fun c => ¬ Disjoint (σ.S c) D.P) D.P fun c hc h0 h => (hs c hc h0).1.resolve_right h
  have h2 := two (fun c => ¬ ¬ Disjoint (σ.S c) D.P) D.Pᶜ fun c hc h0 h =>
    subset_compl_iff_disjoint_right.mpr (not_not.mp h)
  have key : ∀ (Q Q' : ι → Prop) [DecidablePred Q] [DecidablePred Q'],
      ((k₁.keep Q).keep Q') = k.keep fun c => D.Kept c ∧ Q c ∧ Q' c := fun Q Q' _ _ => by
    rw [hk₁, Ops.cut, Ops.cut, Ops.keep_keep, Ops.keep_keep, Ops.keep_keep]
    exact Ops.keep_congr fun c => by rw [Kept, mem_union]; tauto
  have k3 : (k.keep fun c => D.Kept c ∧ ¬ ¬ Disjoint (σ.S c) D.P ∧ Disjoint (σ.S c) D.N) = D.farOut :=
    Ops.keep_congr fun c => by rw [not_not]
  have k4 : (k.keep fun c => D.Kept c ∧ ¬ ¬ Disjoint (σ.S c) D.P ∧ ¬ Disjoint (σ.S c) D.N) = D.farInn :=
    Ops.keep_congr fun c => by rw [not_not]
  rw [key, key] at h1 h2
  rw [k3, k4] at h2
  exact ⟨by rw [e1, h1.1, h2.1]; rfl, h2.2⟩

/-- The amplitude `L_*` of the exterior of the band. -/
def far : TwoSided D.N D.Pᶜ q where
  out := L.amp R D.farOut
  inn := L.amp R D.farInn
  supp_out := D.amp_cut_cut.2.1
  supp_inn := D.amp_cut_cut.2.2

/-- The unitary `U_*` of the two outer cuts. -/
def edgeU : TwoSided D.N D.W q where
  out := L.ratio ((k.cut C₀).cut D.Cout) (k.cut C₀)
  inn := L.ratio ((k.cut C₀).cut D.Cinn) (k.cut C₀)
  supp_out := (L.supportedOn_ratio_cut _ _).1.mono D.zone_left_out
  supp_inn := (L.supportedOn_ratio_cut _ _).1.mono (D.zone_left_inn.trans sdiff_subset)

/-- The ratio `G_*` at the outer edges. -/
def edgeG : TwoGates D.N (D.W \ D.P₀) q where
  out := Gate.ofList D.gatesOut
  inn := Gate.ofList D.gatesInn
  supp_out := suppUnion_subset_iff.mpr fun _ hg => D.supp_gatesOut hg
  supp_inn := suppUnion_subset_iff.mpr fun _ hg => D.supp_gatesInn hg

theorem edgeU_isUnitary (hL : L.IsUnitary) : D.edgeU.IsUnitary := ⟨hL.ratio_mem _ _, hL.ratio_mem _ _⟩

/-- **Eq. (251)** for the two cuts at the outer edges of the band. -/
theorem exact_edges (hL : L.IsUnitary) : D.edgeU.prod * L.amp R (k.cut C₀) =
    L.amp R D.bandOut * L.amp R D.bandInn * D.far.prod * D.edgeG.gate.op := by
  have h1 := GateRule.exact_cut hL R (k.cut C₀) (disjoint_union_left.mpr ⟨D.root_out, D.root_inn⟩)
  rw [GateRule.ratio_cut_union D.reach_left, GateRule.ratio_cut_union D.reach_right, D.amp_cut_cut.1,
    ← gprod_gatesOut, ← gprod_gatesInn] at h1
  exact h1

end CutRegions

/-! ### A cut with regular forms -/

/-- **The data of Proposition 10 for a cut of an amplitude**: the regions and the atoms near the cut, and
regular forms for the two sides of the isolated wide band and for the whole inside. -/
structure AmpCut {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι] {σ : Schedule V ι} {q : ℕ}
    (L R : GateRule σ q) (k : σ.Ops q) (C₀ : Finset ι) extends CutRegions L R k C₀ where
  /-- The isolated wide band, outside the cut. -/
  formOut : RegularForm L R toCutRegions.bandOut (P \ N)
  /-- The isolated wide band, inside the cut. -/
  formInn : RegularForm L R toCutRegions.bandInn (P ∩ N)
  /-- The whole inside. -/
  form : RegularForm L R toCutRegions.inner N

namespace AmpCut
variable {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι] {q : ℕ}

/-- **Restricted evolutions on the left.** All pieces are regular, so the regions are sufficient. -/
def ofPatchwork {P : Patchwork V q ι} {R : GateRule P.toSchedule q} {k : P.toSchedule.Ops q} {C₀ : Finset ι}
    (D : CutRegions (P.rule rapid_A) R k C₀) : AmpCut (P.rule rapid_A) R k C₀ where
  toCutRegions := D
  formOut := RegularForm.ofPatchwork P R D.bandOut D.bandOut_supp
  formInn := RegularForm.ofPatchwork P R D.bandInn D.bandInn_supp
  form := RegularForm.ofPatchwork P R D.inner D.inner_supp

/-- **Amplitudes with seams.** All pieces are regular, so the regions are sufficient. -/
def ofSeams {P : Patchwork V q ι} {T : P.toSchedule.Seams} {R₀ : GateRule P.toSchedule q} {k : T.full.Ops q}
    {X₀ X₁ : Finset V} (h : T.Fits k X₀ X₁) {C₀ : Finset ι}
    (D : CutRegions (T.left (P.rule rapid_A)) (T.right R₀) k C₀) :
    AmpCut (T.left (P.rule rapid_A)) (T.right R₀) k C₀ where
  toCutRegions := D
  formOut := RegularForm.ofSeams (h.keep _) D.bandOut_supp
  formInn := RegularForm.ofSeams (h.keep _) D.bandInn_supp
  form := RegularForm.ofSeams (h.keep _) D.inner_supp

variable {σ : Schedule V ι} {L R : GateRule σ q} {k : σ.Ops q} {C₀ : Finset ι} (D : AmpCut L R k C₀)

/-- The unitary `Z_P` of the regular form of the band. -/
def bandZ : TwoSided D.N D.W q where
  out := D.formOut.Z
  inn := D.formInn.Z
  supp_out := D.formOut.supp_Z.mono (sdiff_subset_sdiff D.band_subset Subset.rfl)
  supp_inn := D.formInn.supp_Z.mono (inter_subset_inter_right D.band_subset)

/-- The relative error `E_P` of the band. -/
def bandE : TwoGates D.N D.W q where
  out := D.formOut.gate
  inn := D.formInn.gate
  supp_out := sdiff_subset_sdiff D.band_subset Subset.rfl
  supp_inn := inter_subset_inter_right D.band_subset

theorem bandZ_isUnitary : D.bandZ.IsUnitary := ⟨D.formOut.unitary_Z, D.formInn.unitary_Z⟩

/-- **Eq. (297)** for an amplitude `A` with the band of the cut, and with an arbitrary exterior amplitude. -/
theorem factor_of_edges (hL : L.IsUnitary) {A : Op V q} {Lx : TwoSided D.N D.Pᶜ q}
    (h : D.edgeU.prod * A = L.amp R D.bandOut * L.amp R D.bandInn * Lx.prod * D.edgeG.gate.op) :
    A = (D.edgeU.adjMul D.bandZ).prod * gibbsRoot (D.narrowHam.sum + D.restHam.sum + D.crossHam.sum) *
      Lx.prod * D.bandE.gate.op * D.edgeG.gate.op := by
  refine factor_of_outer_cut (D.edgeU_isUnitary hL)
    (TwoGates.supportedOn_gate (sdiff_subset : D.P \ D.N ⊆ D.P) (inter_subset_left : D.P ∩ D.N ⊆ D.P)) ?_
  rw [D.formOut.eq, D.formInn.eq, mul_regular (K₁ := D.bandOut.K) (K₂ := D.bandInn.K)
    (disjoint_sdiff_inter D.P D.N) D.formInn.supp_Z (Ops.supportedOn_sum D.bandOut_supp)
    (Ops.supportedOn_sum D.bandInn_supp) D.formOut.supp_E] at h
  rw [D.band_K]
  exact h

/-- **Eq. (297)** for the amplitude after the central cut. -/
theorem factor (hL : L.IsUnitary) : L.amp R D.outer * L.amp R D.inner =
    (D.edgeU.adjMul D.bandZ).prod *
      gibbsRoot (D.narrowHam.sum + D.restHam.sum + D.crossHam.sum) * D.far.prod * D.bandE.gate.op *
        D.edgeG.gate.op := by
  rw [← D.amp_cut.1]
  exact D.factor_of_edges hL (D.exact_edges hL)

variable [NeZero q] (hL : L.IsUnitary)
include hL

theorem exists_trace : ∃ τ : ℝ, 0 < τ ∧
    Transport.ptrace D.N ((L.amp R D.inner)ᴴ * L.amp R D.inner) = (τ : ℂ) • 1 := by
  haveI : Nonempty (Word V q) := ⟨fun _ => 0⟩
  exact exists_trace_inside D.amp_cut.2.2 (isUnit_amp hL R D.inner).ne_zero

/-- **The cut in the form of Proposition 10.** The outside and the inside factor of the amplitude after the
cut are `L.amp R D.outer` and `L.amp R D.inner`, and `G` is the ratio at the cut. -/
def linkedCut : LinkedCut V q where
  N := D.N
  P₀ := D.P₀
  P := D.P
  W := D.W
  narrow_subset := D.narrow_subset
  band_subset := D.band_subset
  Kn := D.narrowHam
  Kz := D.restHam
  X := D.crossHam
  herm_Kn := Ops.twoSided_isHermitian
  herm_Kz := Ops.twoSided_isHermitian
  herm_X := Ops.twoSided_isHermitian
  G := Gate.ofList D.gates
  supp_G := suppUnion_subset_iff.mpr fun _ hg => D.supp_gates hg
  Gs := D.edgeG
  E := D.bandE
  U := D.edgeU.adjMul D.bandZ
  unitary_U := (D.edgeU_isUnitary hL).adjMul D.bandZ_isUnitary
  Lx := D.far
  Lo := L.amp R D.outer
  M := L.amp R D.inner
  supp_Lo := D.amp_cut.2.1
  supp_M := D.amp_cut.2.2
  factor := D.factor hL
  τ := (D.exists_trace hL).choose
  τ_pos := (D.exists_trace hL).choose_spec.1
  trace_M := (D.exists_trace hL).choose_spec.2

theorem linkedCut_G : (D.linkedCut hL).G.op = R.ratio (k.cut C₀) k := D.gprod_gates.1

theorem linkedCut_R : (D.linkedCut hL).R = L.amp R (k.cut C₀) := D.amp_cut.1.symm

theorem linkedCut_K₀ : (D.linkedCut hL).K₀ = D.openHam := D.openHam_eq

theorem linkedCut_K : (D.linkedCut hL).K = ∑ c ∈ D.bandAtoms, k c := D.bandHam_eq

theorem linkedCut_Gs : (D.linkedCut hL).Gs.gate.op = gprod D.edgeGates := (gprod_append _ _).symm

theorem linkedCut_GsG : (D.linkedCut hL).GsG.op = gprod D.allGates := by
  rw [CutRegions.allGates, gprod_append, ← D.linkedCut_Gs hL]; rfl

/-- **Eq. (290).** The outside weight, in terms of the inside factor and of the ratio. This is `cutWeight` in
`OrderOnSpins.lean`, by `cutWeight_eq`. -/
theorem linkedCut_Q : (D.linkedCut hL).Q = (((D.linkedCut hL).τ⁻¹ : ℝ) : ℂ) • Transport.ptrace D.N
    ((L.amp R D.inner)ᴴ * L.amp R D.inner * (R.ratio (k.cut C₀) k * (R.ratio (k.cut C₀) k)ᴴ)) := by
  rw [LinkedCut.Q, linkedCut_G]; rfl

end AmpCut

/-! ### The estimates -/

/-- **The errors and the costs near a cut.** All errors are at most `ε` after the similarities by the ratios,
the two ratios have log cost at most `Λ`, and the operators of the band have total norm at most `Λ'`. -/
structure AmpCut.Bounds {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι] {σ : Schedule V ι} {q : ℕ}
    {L R : GateRule σ q} {k : σ.Ops q} {C₀ : Finset ι} (D : AmpCut L R k C₀) (ε Λ Λ' T : ℝ) : Prop where
  time : 1 ≤ T
  /-- The tails of the kernels absorb the norms. -/
  tail : Real.exp (8 * Λ) * Real.exp (-(1 / 8) * Real.exp T) ≤ ε
  /-- The total norm of the band. -/
  norm_band : ∑ c ∈ D.bandAtoms, ‖k c‖ ≤ Λ'
  /-- The cost of the ratio at the central cut, see `Gate.costLE_ofList`. -/
  cost_gates : (Gate.ofList D.gates).CostLE Λ
  /-- The cost of the ratio at the outer edges. -/
  cost_edges : (Gate.ofList D.edgeGates).CostLE Λ
  /-- The costs of the relative errors of the band. -/
  cost_out : D.formOut.gate.CostLE (Λ / 2)
  cost_inn : D.formInn.gate.CostLE (Λ / 2)
  /-- The relative error of the outside part of the band, Eq. (249), and its inverse. -/
  err_out : ‖ginv D.allGates * (D.formOut.E - 1) * gprod D.allGates‖ ≤ ε
  err_out_inv : ‖ginv D.allGates * (D.formOut.Einv - 1) * gprod D.allGates‖ ≤ ε / 3
  /-- The relative error of the inside part of the band and its inverse. -/
  err_inn : ‖ginv D.edgeGates * (D.formInn.E - 1) * gprod D.edgeGates‖ ≤ ε
  err_inn_inv : ‖ginv D.allGates * (D.formInn.Einv - 1) * gprod D.allGates‖ ≤ ε / 3
  /-- The unitary of the inside part of the band. -/
  err_inn_Z : ‖ginv D.gates * (D.formInn.Z - 1) * gprod D.gates‖ ≤ ε
  /-- The errors of the whole inside. They enter only in Eq. (298). -/
  err_form : ‖D.form.E - 1‖ ≤ ε
  err_form_gates : ‖ginv D.gates * (D.form.E - 1) * gprod D.gates‖ ≤ ε
  err_form_Z : ‖ginv D.gates * (D.form.Zᴴ - 1) * gprod D.gates‖ ≤ ε

/-- **The locality estimates for the atoms across the edges of the narrow band**, with the error `e c` for the
atom `c`. The similarities by the ratios hardly move the evolution of `k c` under the Hamiltonian of the open
band, Eq. (247), and this evolution is close to operators that miss the ratio at the central cut. For an atom
off `N` these operators also miss `N`. -/
structure CutRegions.Quiet {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι] {σ : Schedule V ι}
    {q : ℕ} {L R : GateRule σ q} {k : σ.Ops q} {C₀ : Finset ι} (D : CutRegions L R k C₀) (e : ι → ℝ)
    (T : ℝ) : Prop where
  nonneg : ∀ c ∈ D.crossing, 0 ≤ e c
  /-- The similarity by the ratio `G` at the central cut. -/
  quiet_gates : ∀ c ∈ D.crossing, k c ≠ 0 → EvoQuiet D.openHam (Gate.ofList D.gates) (e c) T (k c)
  /-- The similarity by the ratio `G_*` at the outer edges, for the atoms in `N`. -/
  quiet_edges : ∀ c ∈ D.crossing, k c ≠ 0 → ¬ Disjoint (σ.S c) D.N →
    EvoQuiet D.openHam (Gate.ofList D.edgeGates) (e c) T (k c)
  /-- The similarity by the product `G_* G`. -/
  quiet_all : ∀ c ∈ D.crossing, k c ≠ 0 → EvoQuiet D.openHam (Gate.ofList D.allGates) (e c) T (k c)
  /-- The approximation for an atom off `N`. -/
  local_out : ∀ c ∈ D.crossing, k c ≠ 0 → Disjoint (σ.S c) D.N →
    EvoLocal D.openHam (Gate.ofList D.gates) (D.N ∪ (Gate.ofList D.gates).supp) (e c) T (k c)
  /-- The approximation for an atom in `N`. -/
  local_inn : ∀ c ∈ D.crossing, k c ≠ 0 → ¬ Disjoint (σ.S c) D.N →
    EvoLocal D.openHam (Gate.ofList D.gates) (Gate.ofList D.gates).supp (e c) T (k c)

namespace CutRegions
variable {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι] {σ : Schedule V ι} {q : ℕ}
  {L R : GateRule σ q} {k : σ.Ops q} {C₀ : Finset ι} {D : CutRegions L R k C₀} {e : ι → ℝ} {ε T : ℝ}

/-- The errors of a part of the crossing atoms. -/
theorem Quiet.sum_le (h : D.Quiet e T) (he : ∑ c ∈ D.crossing, e c ≤ ε) (Q : ι → Prop) [DecidablePred Q] :
    ∑ c ∈ D.crossing with Q c, e c ≤ ε :=
  (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun c hc _ => h.nonneg c hc).trans he

theorem Quiet.evoQuiet_sum (h : D.Quiet e T) (he : ∑ c ∈ D.crossing, e c ≤ ε) {H : Op V q} {A : Gate V q}
    (Q : ι → Prop) [DecidablePred Q] (hA : ∀ c ∈ D.crossing, k c ≠ 0 → Q c → EvoQuiet H A (e c) T (k c)) :
    EvoQuiet H A ε T (∑ c ∈ D.crossing with Q c, k c) := by
  refine (EvoQuiet.sum fun c hc => ?_).mono (h.sum_le he Q)
  obtain ⟨h1, h2⟩ := mem_filter.mp hc
  by_cases h0 : k c = 0
  · rw [h0]; exact evoQuiet_zero H A (h.nonneg c h1) T
  · exact hA c h1 h0 h2

theorem Quiet.evoLocal_sum (h : D.Quiet e T) (he : ∑ c ∈ D.crossing, e c ≤ ε) {H : Op V q} {A : Gate V q}
    {Z : Finset V} (Q : ι → Prop) [DecidablePred Q]
    (hA : ∀ c ∈ D.crossing, k c ≠ 0 → Q c → EvoLocal H A Z (e c) T (k c)) :
    EvoLocal H A Z ε T (∑ c ∈ D.crossing with Q c, k c) := by
  refine (EvoLocal.sum fun c hc => ?_).mono (h.sum_le he Q)
  obtain ⟨h1, h2⟩ := mem_filter.mp hc
  by_cases h0 : k c = 0
  · rw [h0]; exact evoLocal_zero H A Z (h.nonneg c h1) T
  · exact hA c h1 h0 h2

end CutRegions

namespace AmpCut
variable {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι] {σ : Schedule V ι} {q : ℕ}
  {L R : GateRule σ q} {k : σ.Ops q} {C₀ : Finset ι} {D : AmpCut L R k C₀} {ε Λ Λ' T : ℝ} {e : ι → ℝ}

/-- **Uniform hypotheses.** After the similarities by all four lists the errors of all three regular forms are
at most `ε / 3`. The empty list stands for the operator norm. -/
theorem bounds_of_close (time : 1 ≤ T) (tail : Real.exp (8 * Λ) * Real.exp (-(1 / 8) * Real.exp T) ≤ ε)
    (norm_band : ∑ c ∈ D.bandAtoms, ‖k c‖ ≤ Λ') (cost_gates : (Gate.ofList D.gates).CostLE Λ)
    (cost_edges : (Gate.ofList D.edgeGates).CostLE Λ) (hΛ : ε ≤ Λ)
    (h : ∀ N ∈ [[], D.gates, D.edgeGates, D.allGates], D.formOut.CloseAfter N (ε / 3) ∧
      D.formInn.CloseAfter N (ε / 3) ∧ D.form.CloseAfter N (ε / 3)) : D.Bounds ε Λ Λ' T := by
  have hε : 0 < ε := lt_of_lt_of_le (by positivity) tail
  have hε3 : ε / 3 ≤ ε := by linarith
  obtain ⟨o0, i0, f0⟩ := h [] (by simp)
  obtain ⟨-, i1, f1⟩ := h D.gates (by simp)
  obtain ⟨-, i2, -⟩ := h D.edgeGates (by simp)
  obtain ⟨o3, i3, -⟩ := h D.allGates (by simp)
  have plain : ∀ {Y : Op V q}, ‖ginv [] * (Y - 1) * gprod []‖ ≤ ε / 3 → ‖Y - 1‖ ≤ ε / 3 := fun {Y} h => by
    have e1 : ginv [] * (Y - 1) * gprod [] = Y - 1 := by simp [ginv, gprod]
    rwa [e1] at h
  have cost : ∀ {Y : Op V q}, ‖Y - 1‖ ≤ ε / 3 → ‖Y‖ ≤ Real.exp (Λ / 2) := fun h =>
    (norm_le_exp_of_sub_one h).trans (Real.exp_le_exp.mpr (by linarith))
  exact {
    time := time
    tail := tail
    norm_band := norm_band
    cost_gates := cost_gates
    cost_edges := cost_edges
    cost_out := ⟨cost (plain (o0 D.formOut.E (by simp))), cost (plain (o0 D.formOut.Einv (by simp)))⟩
    cost_inn := ⟨cost (plain (i0 D.formInn.E (by simp))), cost (plain (i0 D.formInn.Einv (by simp)))⟩
    err_out := (o3 _ (by simp)).trans hε3
    err_out_inv := o3 _ (by simp)
    err_inn := (i2 _ (by simp)).trans hε3
    err_inn_inv := i3 _ (by simp)
    err_inn_Z := (i1 _ (by simp)).trans hε3
    err_form := (plain (f0 _ (by simp))).trans hε3
    err_form_gates := (f1 _ (by simp)).trans hε3
    err_form_Z := (f1 _ (by simp)).trans hε3 }

variable [NeZero q] (hL : L.IsUnitary)

/-- **The hypotheses of Proposition 10** follow from the bounds and from the locality estimates. -/
theorem estimates (h : D.Bounds ε Λ Λ' T) (hq : D.Quiet e T) (he : ∑ c ∈ D.crossing, e c ≤ ε)
    (hs : linkedErr ε Λ Λ' T ≤ 1) : (D.linkedCut hL).Estimates ε Λ Λ' T where
  time := h.time
  tail := h.tail
  norm_K := D.norm_band_le.trans h.norm_band
  cost_G := h.cost_gates
  cost_Gs := by
    have h1 := h.cost_edges
    constructor
    · rw [D.linkedCut_Gs hL]; exact h1.1
    · have h2 : (D.linkedCut hL).Gs.gate.inv = ginv D.edgeGates := (ginv_append _ _).symm
      rw [h2]; exact h1.2
  cost_E := by
    have h1 := h.cost_out.mul h.cost_inn
    rw [add_halves] at h1
    exact h1
  quiet_G_out := by
    rw [D.linkedCut_K₀ hL]
    exact hq.evoQuiet_sum he _ fun c hc h0 _ => hq.quiet_gates c hc h0
  quiet_G_inn := by
    rw [D.linkedCut_K₀ hL]
    exact hq.evoQuiet_sum he _ fun c hc h0 _ => hq.quiet_gates c hc h0
  quiet_GsG_out := by
    rw [D.linkedCut_K₀ hL]
    exact hq.evoQuiet_sum he _ fun c hc h0 _ => (hq.quiet_all c hc h0).congr (D.linkedCut_GsG hL).symm
  quiet_GsG_inn := by
    rw [D.linkedCut_K₀ hL]
    exact hq.evoQuiet_sum he _ fun c hc h0 _ => (hq.quiet_all c hc h0).congr (D.linkedCut_GsG hL).symm
  quiet_Gs_inn := by
    rw [D.linkedCut_K₀ hL]
    exact hq.evoQuiet_sum he _ fun c hc h0 h1 => (hq.quiet_edges c hc h0 h1).congr (D.linkedCut_Gs hL).symm
  local_out := by
    rw [D.linkedCut_K₀ hL]
    exact hq.evoLocal_sum he _ fun c hc h0 h1 => hq.local_out c hc h0 h1
  local_inn := by
    rw [D.linkedCut_K₀ hL]
    exact hq.evoLocal_sum he _ fun c hc h0 h1 => hq.local_inn c hc h0 h1
  err_inv := by
    haveI : Nonempty (Word V q) := ⟨fun _ => 0⟩
    have h1 := norm_sim_mul_sub_one_le (D.linkedCut hL).GsG (M := D.formInn.Einv) (N := D.formOut.Einv)
      (a := ε / 3) (b := ε / 3) (by rw [sim_eq_list (D.linkedCut_GsG hL)]; exact h.err_inn_inv)
      (by rw [sim_eq_list (D.linkedCut_GsG hL)]; exact h.err_out_inv)
    have h2 : 0 ≤ ε / 3 := (norm_nonneg _).trans h.err_inn_inv
    have h3 := LinkedCutAux.small_of_linkedErr (zero_le_one.trans h.time) h.cost_gates.nonneg
      ((sum_nonneg fun _ _ => norm_nonneg _).trans h.norm_band) ((norm_nonneg _).trans h.err_form) hs
    refine h1.trans ?_
    nlinarith [Real.exp_pos (-T)]
  err_out := by rw [sim_eq_list (D.linkedCut_GsG hL)]; exact h.err_out
  err_inn := by rw [sim_eq_list (D.linkedCut_Gs hL)]; exact h.err_inn
  inside := by
    have hG : (Gate.ofList D.gates).supp ⊆ D.P₀ := suppUnion_subset_iff.mpr fun _ hg => D.supp_gates hg
    refine ⟨D.form.Z, gibbsRoot D.inner.K, D.form.E, D.edgeU.inn, D.bandZ.inn, D.form.supp_Z,
      ((Ops.supportedOn_sum D.inner_supp).smul _).exp, D.form.supp_E, D.form.eq, D.form.unitary_Z,
      Restoration.gibbsRoot_isHermitian (Ops.sum_isHermitian _ _), ?_,
      D.formInn.supp_Z.mono inter_subset_right, (D.edgeU_isUnitary hL).2, rfl, h.err_form, ?_, ?_, ?_⟩
    · refine (L.supportedOn_ratio_cut (k.cut C₀) D.Cinn).1.mono (D.zone_left_inn.trans fun x hx => ?_)
      obtain ⟨h1, h2⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨(mem_inter.mp h1).2, fun h3 => h2 (hG h3)⟩
    · exact h.err_form_gates
    · exact h.err_form_Z
    · exact h.err_inn_Z

/-- **Proposition 10 for a cut of an amplitude.** There are gates `T'`, `D'` and `κ` on `W` with
`T' (L_o M) κ = (L_o M) G_∂`. The product `κ κ†` agrees with the outside weight in relative order, and `T'` is
nearly an isometry on the average over the density of the inside. See `LinkedCut.Linked` for all assertions.
-/
theorem exists_linked (h : D.Bounds ε Λ Λ' T) (hq : D.Quiet e T) (he : ∑ c ∈ D.crossing, e c ≤ ε)
    (hs : linkedErr ε Λ Λ' T ≤ 1) :
    ∃ T' D' κ : Gate V q, (D.linkedCut hL).Linked T' D' κ (linkedErr ε Λ Λ' T) Λ :=
  linked_cut _ (estimates hL h hq he hs) hs

variable {hL} {T' D' κ : Gate V q} {η : ℝ}

/-- **The amplitude in terms of the gates of Proposition 10**: `U_∂ L = (L_o M) G_∂ = T' (L_o M) κ`. -/
theorem amp_of_linked (h : (D.linkedCut hL).Linked T' D' κ η Λ) :
    L.ratio (k.cut C₀) k * L.amp R k = L.amp R D.outer * L.amp R D.inner * R.ratio (k.cut C₀) k ∧
      T'.op * (L.amp R D.outer * L.amp R D.inner) * κ.op =
        L.amp R D.outer * L.amp R D.inner * R.ratio (k.cut C₀) k := by
  have h1 := h.linked
  rw [D.linkedCut_G hL] at h1
  exact ⟨D.exact hL, h1⟩

/-- **The log costs** of the three gates. -/
theorem costs_of_linked (h : (D.linkedCut hL).Linked T' D' κ η Λ) (hb : D.Bounds ε Λ Λ' T) :
    T'.CostLE (1 + 6 * Λ + Λ') ∧ D'.CostLE 1 ∧ κ.CostLE (1 + Λ) := by
  haveI : Nonempty (Word V q) := ⟨fun _ => 0⟩
  obtain ⟨h1, h2, h3⟩ := h.costs hb.cost_gates.nonneg
  have h4 : ‖(D.linkedCut hL).K‖ ≤ Λ' := by
    rw [D.linkedCut_K hL]; exact (norm_sum_le _ _).trans hb.norm_band
  exact ⟨h1.mono (by linarith), h2, h3⟩

end AmpCut

/-! ### The cut on the torus -/

section Torus
variable {L₀ q r₀ : ℕ} [NeZero L₀] {ι : Type*} [DecidableEq ι] {σ : Schedule (Site L₀) ι}
  {L R : GateRule σ q} {k : σ.Ops q} {C₀ : Finset ι} {b T : ℝ} {l₀ : ι → ℕ}

/-- **The locality estimates for the crossing atoms** from the data for every atom. The Hamiltonian of the
open band is written as a sum of ordinary terms in the band and of large terms. No term acts on both sides of
the cut. -/
theorem CutRegions.quiet_of_lines [NeZero q] (D : CutRegions L R k C₀) {B : Type*} [Fintype B]
    {H : CoreHam L₀ q r₀ b B} (hH : H.total = D.openHam) (hW : ∀ Z ∈ H.F, H.H.term Z ≠ 0 → Z ⊆ D.P)
    (hN : H.Sided D.N)
    (hq : ∀ c ∈ D.crossing, k c ≠ 0 → H.QuietData D.P D.allGates T (σ.S c) (l₀ c)) :
    D.Quiet (fun c => ‖k c‖ * Real.exp (-(quietRate r₀ * l₀ c * Real.log (l₀ c)))) T := by
  have key : ∀ (N : List (Gate (Site L₀) q)), N.Sublist D.allGates → ∀ c ∈ D.crossing, k c ≠ 0 →
      EvoQuiet D.openHam (Gate.ofList N) (‖k c‖ * Real.exp (-(quietRate r₀ * l₀ c * Real.log (l₀ c)))) T
        (k c) := fun N hs c hc h0 => by
    have h := (hq c hc h0).sublist hs
    rw [← hH]
    exact H.evoQuiet hW h.scale h.isCut h.subset h.coneCost h.miss ((k.supp c).mono h.supp)
  refine ⟨fun c _ => by positivity, key _ D.gates_sublist, fun c hc h0 _ => key _ D.edgeGates_sublist c hc h0,
    key _ (List.Sublist.refl _), fun c hc h0 h1 => ?_, fun c hc h0 h1 => ?_⟩
  · have h := (hq c hc h0).sublist D.gates_sublist
    rw [← hH]
    exact H.evoLocal hW h.scale h.isCut h.subset h.coneCost h.miss ((k.supp c).mono h.supp) (k.herm c)
      (Or.inr ⟨hN, (k.supp c).mono (subset_compl_iff_disjoint_right.mpr h1)⟩)
  · have h := (hq c hc h0).sublist D.gates_sublist
    rw [← hH]
    have h2 := H.evoLocal hW h.scale h.isCut h.subset h.coneCost h.miss ((k.supp c).mono h.supp) (k.herm c)
      (M := ∅) (Or.inl rfl)
    rwa [empty_union] at h2

/-- **The Hamiltonian of the open band.** Let the atoms with `ord c` be terms of an interaction `H`, one for
every support. The other atoms are large terms. Then `CoreHam.ofAtoms` satisfies the hypotheses on the
Hamiltonian in `quiet_of_lines`. -/
theorem CutRegions.openHam_ofAtoms (D : CutRegions L R k C₀) {H : Interaction L₀ q r₀ b} {ord : ι → Prop}
    (hk : ∀ c ∈ D.openAtoms, ord c → k c ≠ 0 → k c = H.term (σ.S c))
    (hS : ∀ c ∈ D.openAtoms, ∀ c' ∈ D.openAtoms, ord c → ord c' → k c ≠ 0 → k c' ≠ 0 →
      σ.S c = σ.S c' → c = c') :
    (CoreHam.ofAtoms H k D.openAtoms ord).total = D.openHam ∧
      (∀ Z ∈ (CoreHam.ofAtoms H k D.openAtoms ord).F,
        (CoreHam.ofAtoms H k D.openAtoms ord).H.term Z ≠ 0 → Z ⊆ D.P) ∧
      (CoreHam.ofAtoms H k D.openAtoms ord).Sided D.N :=
  ⟨CoreHam.ofAtoms_total hk hS,
    CoreHam.ofAtoms_region fun _ hc h0 => (D.band_supp (mem_filter.mp hc).1 h0).1,
    CoreHam.ofAtoms_sided fun _ hc h0 => (D.band_supp (mem_filter.mp hc).1 h0).2⟩

variable {D : AmpCut L R k C₀} {ε Λ Λ' : ℝ} [NeZero q] (hL : L.IsUnitary)

/-- **Proposition 10 for a cut of an amplitude on the torus.** The hypotheses are the supports and the regular
forms in `D`, the bounds for the errors and the costs in `h`, and for every atom across the edges of the
narrow band the data `CoreHam.QuietData`: a start `S₀`, a region `E` that contains what matters for the
evolution from `S₀` and misses all gates, and the costs of the gates near `E`. -/
theorem AmpCut.exists_linked_of_lines {B : Type*} [Fintype B] {H : CoreHam L₀ q r₀ b B}
    (hH : H.total = D.openHam) (hW : ∀ Z ∈ H.F, H.H.term Z ≠ 0 → Z ⊆ D.P) (hN : H.Sided D.N)
    (h : D.Bounds ε Λ Λ' T)
    (hq : ∀ c ∈ D.crossing, k c ≠ 0 → H.QuietData D.P D.allGates T (σ.S c) (l₀ c))
    (he : ∑ c ∈ D.crossing, ‖k c‖ * Real.exp (-(quietRate r₀ * l₀ c * Real.log (l₀ c))) ≤ ε)
    (hs : linkedErr ε Λ Λ' T ≤ 1) :
    ∃ T' D' κ : Gate (Site L₀) q, (D.linkedCut hL).Linked T' D' κ (linkedErr ε Λ Λ' T) Λ :=
  AmpCut.exists_linked hL h (D.quiet_of_lines hH hW hN hq) he hs

/-- **Proposition 10 for a cut of an amplitude on the torus**, with the Hamiltonian of the open band given by
the atoms. The atoms with `ord c` are terms of an interaction `H`, one for every support, and the others are
large terms of arbitrary norm. -/
theorem AmpCut.exists_linked_of_atoms {H : Interaction L₀ q r₀ b} {ord : ι → Prop}
    (hk : ∀ c ∈ D.openAtoms, ord c → k c ≠ 0 → k c = H.term (σ.S c))
    (hS : ∀ c ∈ D.openAtoms, ∀ c' ∈ D.openAtoms, ord c → ord c' → k c ≠ 0 → k c' ≠ 0 →
      σ.S c = σ.S c' → c = c') (h : D.Bounds ε Λ Λ' T)
    (hq : ∀ c ∈ D.crossing, k c ≠ 0 →
      (CoreHam.ofAtoms H k D.openAtoms ord).QuietData D.P D.allGates T (σ.S c) (l₀ c))
    (he : ∑ c ∈ D.crossing, ‖k c‖ * Real.exp (-(quietRate r₀ * l₀ c * Real.log (l₀ c))) ≤ ε)
    (hs : linkedErr ε Λ Λ' T ≤ 1) :
    ∃ T' D' κ : Gate (Site L₀) q, (D.linkedCut hL).Linked T' D' κ (linkedErr ε Λ Λ' T) Λ :=
  have h1 := D.openHam_ofAtoms hk hS
  AmpCut.exists_linked_of_lines hL h1.1 h1.2.1 h1.2.2 h hq he hs

end Torus

/-! ### The density of the inside -/

/-- **Lemma 15 for the inside of a cut.** If the operators at every site of a set `Y` in the inside have total
norm at most `b`, then the normalized density of the inside has norm at most
`3 exp (-3 |Y| exp (-8 (1 + b)))`. The operators at the other sites are arbitrary. -/
theorem AmpCut.norm_m_le {V ι : Type} [Fintype V] [DecidableEq V] [DecidableEq ι] {σ : Schedule V ι} {q : ℕ}
    [NeZero q] {L R : GateRule σ q} {k : σ.Ops q} {C₀ : Finset ι} (D : AmpCut L R k C₀) (hL : L.IsUnitary)
    (hq : 2 ≤ q) {Y : Finset V} (hY : Y ⊆ D.N) {b : ℝ}
    (hb : ∀ x ∈ Y, ∑ c ∈ σ.atoms with x ∈ σ.S c, ‖k c‖ ≤ b) (hb0 : 0 ≤ b) (hE : ‖D.form.E - 1‖ ≤ 1 / 4) :
    ‖(D.linkedCut hL).m‖ ≤ 3 * Real.exp (-(3 * #Y * Real.exp (-8 * (1 + b)))) := by
  set C := D.linkedCut hL with hC
  have hle : ∀ c, ‖D.inner c‖ ≤ ‖k c‖ := fun c => by
    by_cases h1 : c ∉ C₀ ∧ ¬ Disjoint (σ.S c) D.N
    · rw [CutRegions.inner, Ops.keep_of_pos (A := fun c => c ∉ C₀ ∧ ¬ Disjoint (σ.S c) D.N) h1]
    · rw [CutRegions.inner, Ops.keep_of_neg (A := fun c => c ∉ C₀ ∧ ¬ Disjoint (σ.S c) D.N) h1, norm_zero]
      exact norm_nonneg _
  have hK : ∑ a : σ.atoms, D.inner a = D.inner.K := sum_coe_sort σ.atoms fun c => D.inner c
  obtain ⟨t, m, -, h1, -, -, h2, h3⟩ := exists_density_on hq (fun a : σ.atoms => D.inner a)
    (fun a => σ.S a ∩ D.N) (fun a => by
      dsimp only
      by_cases h0 : D.inner a = 0
      · rw [h0]; exact supportedOn_zero _
      · rw [inter_eq_left.mpr (D.inner_supp a a.2 h0)]; exact D.inner.supp a)
    (fun a => D.inner.herm a) (fun a => inter_subset_right) hY (b := b) (fun x hx => by
      refine le_trans ?_ (hb x hx)
      calc ∑ a ∈ (univ : Finset σ.atoms).filter fun a => x ∈ σ.S a.1 ∩ D.N, ‖D.inner a.1‖
          ≤ ∑ a ∈ (univ : Finset σ.atoms).filter fun a => x ∈ σ.S a.1, ‖k a.1‖ := by
            refine (sum_le_sum fun a _ => hle a.1).trans (sum_le_sum_of_subset_of_nonneg (fun a ha => ?_)
              fun _ _ _ => norm_nonneg _)
            exact mem_filter.mpr ⟨mem_univ _, (mem_inter.mp (mem_filter.mp ha).2).1⟩
        _ = _ := by
            rw [sum_filter, sum_filter]
            exact sum_coe_sort σ.atoms fun c => if x ∈ σ.S c then ‖k c‖ else 0)
    hb0 D.form.unitary_Z (M := C.M) (by rw [hK]; exact D.form.eq) hE C.supp_M
  -- the two normalized densities agree
  haveI : Nonempty (Word V q) := ⟨fun _ => 0⟩
  have h4 : (C.τ : ℂ) • C.m = (t : ℂ) • m := C.M_mul_adj.symm.trans h1
  have h5 : (C.τ : ℂ) = t := by
    have h6 := congrArg (Transport.ptrace D.N) h4
    have h7 : Transport.ptrace D.N C.m = 1 := C.ptrace_m
    rw [map_smul, map_smul, h2, h7] at h6
    exact smul_left_injective ℂ (one_ne_zero : (1 : Op V q) ≠ 0) h6
  have h6 : C.m = m := by
    rw [← h5] at h4
    exact smul_right_injective _ (Complex.ofReal_ne_zero.mpr C.τ_pos.ne') h4
  rw [h6]; exact h3

/-! ### Several cuts at once -/

/-- **Several cuts of one amplitude**, as in one pass of the assembly. The data of each cut belong to the full
operators `k`. The other cuts are away, so they do not matter for the band and for the inside of a cut. -/
structure CutFamily {V ι I : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι] [Fintype I]
    {σ : Schedule V ι} {q : ℕ} (L R : GateRule σ q) (k : σ.Ops q) (C₀ : I → Finset ι) where
  /-- The data of each cut. -/
  cut : ∀ i, AmpCut L R k (C₀ i)
  /-- The anchors have nonempty supports. -/
  nonempty : ∀ a ∈ σ.order, (σ.S a).Nonempty
  /-- The insides and the neighborhoods of different cuts are disjoint. -/
  disjoint : ∀ i j, i ≠ j → Disjoint ((cut i).W ∪ (cut i).N) ((cut j).W ∪ (cut j).N)

namespace CutRegions
variable {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι] {σ : Schedule V ι} {q : ℕ}
  {L R : GateRule σ q} {k : σ.Ops q} {C₀ : Finset ι}

/-- The same regions after the deletion of further atoms. -/
def delete (D : CutRegions L R k C₀) (s : Finset ι) : CutRegions L R (k.cut s) C₀ where
  N := D.N
  P₀ := D.P₀
  P := D.P
  W := D.W
  Cout := D.Cout
  Cinn := D.Cinn
  X := D.X
  narrow_subset := D.narrow_subset
  band_subset := D.band_subset
  root := D.root
  root_out := D.root_out
  root_inn := D.root_inn
  side c hc h1 h0 := D.side c hc h1 (cut_ne_zero h0).2
  band c hc h1 h2 h3 h0 := D.band c hc h1 h2 h3 (cut_ne_zero h0).2
  narrow c hc h1 h2 h3 h4 h0 := D.narrow c hc h1 h2 h3 h4 (cut_ne_zero h0).2
  zone_left := D.zone_left
  zone_right := D.zone_right
  zone_left_out := D.zone_left_out
  zone_right_out := D.zone_right_out
  zone_left_inn := D.zone_left_inn
  zone_right_inn := D.zone_right_inn
  reach_left := D.reach_left
  reach_right := D.reach_right

end CutRegions

namespace CutFamily
variable {V ι I : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι] [Fintype I] {σ : Schedule V ι} {q : ℕ}
  {L R : GateRule σ q} {k : σ.Ops q} {C₀ : I → Finset ι} (F : CutFamily L R k C₀)

/-- The cut rotation, the ratio of the left rule. -/
def u (_ : CutFamily L R k C₀) (i : I) : Op V q := L.ratio (k.cut (C₀ i)) k

/-- The ratio of the right rule. -/
def g (_ : CutFamily L R k C₀) (i : I) : Op V q := R.ratio (k.cut (C₀ i)) k

/-- The atoms outside all cuts. -/
def outer : σ.Ops q := k.keep fun c => c ∉ univ.biUnion C₀ ∧ ∀ i, Disjoint (σ.S c) (F.cut i).N

/-- The outside factor of the amplitude after all cuts. -/
def RO : Op V q := L.amp R F.outer

/-- The factor inside the cut `i`. Its regular form is `(F.cut i).form`. -/
def Rin (i : I) : Op V q := L.amp R (F.cut i).inner

/-- The anchors that are deleted by the other cuts. -/
def others (_ : CutFamily L R k C₀) (i : I) : Finset ι := univ.biUnion C₀ \ C₀ i

theorem union_others (i : I) : C₀ i ∪ F.others i = univ.biUnion C₀ :=
  union_sdiff_of_subset (subset_biUnion_of_mem C₀ (mem_univ i))

/-! #### The other cuts are away -/

theorem disjoint_N (i j : I) (h : i ≠ j) : Disjoint (F.cut i).N (F.cut j).N :=
  (F.disjoint i j h).mono subset_union_right subset_union_right

theorem disjoint_W (i j : I) (h : i ≠ j) : Disjoint (F.cut i).W (F.cut j).W :=
  (F.disjoint i j h).mono subset_union_left subset_union_left

theorem exists_of_mem_others {i : I} {c : ι} (h : c ∈ F.others i) : ∃ j, i ≠ j ∧ c ∈ C₀ j := by
  obtain ⟨h1, h2⟩ := mem_sdiff.mp h
  obtain ⟨j, -, hj⟩ := mem_biUnion.mp h1
  exact ⟨j, fun e => h2 (e ▸ hj), hj⟩

/-- The atoms of the other cuts miss the neighborhood and the inside of the cut `i`. -/
theorem others_away {i : I} {c : ι} (h : c ∈ F.others i) (hc : c ∈ σ.atoms) :
    Disjoint (σ.S c) ((F.cut i).W ∪ (F.cut i).N) := by
  obtain ⟨j, hij, hj⟩ := F.exists_of_mem_others h
  have h1 : c ∈ σ.order := (mem_atoms.mp hc).resolve_left fun h2 => disjoint_left.mp (F.cut j).root hj h2
  have h2 : σ.S c ⊆ (F.cut j).W := ((R.toLayout.supp_subset_zone hj h1).trans (F.cut j).zone_right).trans
    ((F.cut j).narrow_subset.trans (F.cut j).band_subset)
  exact ((F.disjoint i j hij).mono_right (h2.trans subset_union_left)).symm

/-- The other cuts do not change the data at the anchors that are reached from a cut near the cut `i`. -/
theorem others_apply {R' : GateRule σ q} (hz : ∀ j, R'.zone (C₀ j) ⊆ (F.cut j).W) {i : I} {C : Finset ι}
    (hC : R'.zone C ⊆ (F.cut i).W) : ∀ a ∈ R'.reach C, ∀ c ∈ R'.data a, k.cut (F.others i) c = k c :=
  fun a ha c hc => by
    refine Ops.cut_of_notMem fun h => ?_
    obtain ⟨j, hij, hj⟩ := F.exists_of_mem_others h
    exact reach_ne F.nonempty (F.disjoint_W i j hij) hC (hz j) a ha
      (Layout.mem_reach_of_affected (Layout.mem_order_of_mem_reach ha) ⟨c, hj, hc⟩)

theorem zone_right (i : I) : R.zone (C₀ i) ⊆ (F.cut i).W :=
  (F.cut i).zone_right.trans ((F.cut i).narrow_subset.trans (F.cut i).band_subset)

/-- The pieces near the cut `i` do not change if the other cuts are made. -/
theorem amp_keep_others (i : I) (Q : ι → Prop) [DecidablePred Q]
    (hQ : ∀ c, Q c → ¬ Disjoint (σ.S c) ((F.cut i).W ∪ (F.cut i).N)) :
    L.amp R ((k.cut (F.others i)).keep Q) = L.amp R (k.keep Q) :=
  GateRule.amp_congr_ops fun c hc => by
    by_cases h : Q c
    · rw [Ops.keep_of_pos h, Ops.keep_of_pos h, Ops.cut_of_notMem fun h1 => hQ c h (F.others_away h1 hc)]
    · rw [Ops.keep_of_neg h, Ops.keep_of_neg h]

/-! #### The amplitude after all cuts -/

theorem side {c : ι} (hc : c ∈ σ.atoms) (h : c ∉ univ.biUnion C₀) (h0 : k c ≠ 0) (i : I) :
    σ.S c ⊆ (F.cut i).N ∨ Disjoint (σ.S c) (F.cut i).N :=
  (F.cut i).side c hc (fun h1 => h (mem_biUnion.mpr ⟨i, mem_univ i, h1⟩)) h0

theorem supp_Rin (i : I) : SupportedOn (F.cut i).N (F.Rin i) := (F.cut i).amp_cut.2.2

theorem supp_RO (i : I) : SupportedOn (F.cut i).Nᶜ F.RO := GateRule.supportedOn_amp fun c _ h0 => by
  by_contra h1
  exact h0 (Ops.keep_of_neg fun h2 => h1 (subset_compl_iff_disjoint_right.mpr (h2.2 i)))

theorem comm_Rin (i j : I) (h : i ≠ j) : Commute (F.Rin i) (F.Rin j) :=
  (F.supp_Rin i).commute (F.supp_Rin j) (F.disjoint_N i j h)

/-- **The amplitude after all cuts** is the product of the outside factor and of the factors of the insides.
-/
theorem amp_cut : L.amp R (k.cut (univ.biUnion C₀)) = F.RO * cprod univ F.Rin := by
  classical
  have key : ∀ s : Finset I, L.amp R (k.cut (univ.biUnion C₀)) =
      L.amp R (k.keep fun c => c ∉ univ.biUnion C₀ ∧ ∀ i ∈ s, Disjoint (σ.S c) (F.cut i).N) *
        cprod s F.Rin := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [cprod_empty, Matrix.mul_one, Ops.cut]
      exact congrArg _ (Ops.keep_congr fun c => by simp)
    | insert i s hi ih =>
      set Q : ι → Prop := fun c => c ∉ univ.biUnion C₀ ∧ ∀ i ∈ s, Disjoint (σ.S c) (F.cut i).N with hQ
      have h1 := (amp_eq_keep_mul_keep (k := k.keep Q) (A := fun c => Disjoint (σ.S c) (F.cut i).N)
        (X := (F.cut i).Nᶜ) (Y := (F.cut i).N) L R disjoint_compl_left fun c hc h0 => by
          have h1 : Q c := by_contra fun h1 => h0 (Ops.keep_of_neg h1)
          rw [Ops.keep_of_pos h1] at h0
          by_cases h3 : Disjoint (σ.S c) (F.cut i).N
          · exact Or.inl ⟨h3, subset_compl_iff_disjoint_right.mpr h3⟩
          · exact Or.inr ⟨h3, (F.side hc h1.1 h0 i).resolve_right h3⟩).1
      have h2 : ((k.keep Q).keep fun c => Disjoint (σ.S c) (F.cut i).N) =
          k.keep fun c => c ∉ univ.biUnion C₀ ∧ ∀ j ∈ insert i s, Disjoint (σ.S c) (F.cut j).N := by
        rw [Ops.keep_keep]
        exact Ops.keep_congr fun c => by rw [hQ, forall_mem_insert]; tauto
      -- the atoms in `N i` are away from the other cuts
      have h3 : L.amp R ((k.keep Q).keep fun c => ¬ Disjoint (σ.S c) (F.cut i).N) = F.Rin i := by
        rw [Ops.keep_keep]
        refine GateRule.amp_congr_ops fun c hc => ?_
        by_cases h0 : k c = 0
        · have : ∀ (A : ι → Prop) [DecidablePred A], k.keep A c = 0 := fun A _ => by
            by_cases h4 : A c
            · rw [Ops.keep_of_pos h4, h0]
            · exact Ops.keep_of_neg h4
          rw [this, CutRegions.inner, this]
        · by_cases h4 : c ∉ C₀ i ∧ ¬ Disjoint (σ.S c) (F.cut i).N
          · have h5 : c ∉ univ.biUnion C₀ := fun h5 => h4.2 ((F.others_away (mem_sdiff.mpr ⟨h5, h4.1⟩)
              hc).mono_right subset_union_right)
            rw [CutRegions.inner,
              Ops.keep_of_pos (A := fun c => c ∉ C₀ i ∧ ¬ Disjoint (σ.S c) (F.cut i).N) h4]
            refine Ops.keep_of_pos ⟨⟨h5, fun j hj => ?_⟩, h4.2⟩
            exact (F.disjoint_N i j fun e => hi (e ▸ hj)).mono_left ((F.side hc h5 h0 i).resolve_right h4.2)
          · rw [CutRegions.inner,
              Ops.keep_of_neg (A := fun c => c ∉ C₀ i ∧ ¬ Disjoint (σ.S c) (F.cut i).N) h4]
            exact Ops.keep_of_neg fun h5 => h4 ⟨fun h6 => h5.1.1 (mem_biUnion.mpr ⟨i, mem_univ i, h6⟩), h5.2⟩
      rw [ih, h1, h2, h3, cprod_insert hi F.comm_Rin, Matrix.mul_assoc]
  rw [key univ, RO, outer]
  congr 2
  exact Ops.keep_congr fun c => by simp

include F in
theorem root : Disjoint (univ.biUnion C₀) σ.root :=
  (disjoint_biUnion_left _ _ _).mpr fun i _ => (F.cut i).root

/-- The ratio of a rule for all cuts is the product of the ratios. -/
theorem ratio_eq_cprod {R' : GateRule σ q} (h : ∀ i, R'.zone (C₀ i) ⊆ (F.cut i).W) :
    R'.ratio (k.cut (univ.biUnion C₀)) k = cprod univ fun i => R'.ratio (k.cut (C₀ i)) k := by
  rw [← suppUnion_toList, GateRule.ratio_cut_suppUnion ((nodup_toList _).pairwise_of_forall_ne
    fun i _ j _ hij => reach_ne F.nonempty (F.disjoint_W i j hij) (h i) (h j))]
  rfl

/-- **Eq. (251)** for all cuts at once, the field `cut` of `CutPass`. -/
theorem exact (hL : L.IsUnitary) : cprod univ F.u * L.amp R k = F.RO * cprod univ F.Rin * cprod univ F.g := by
  have h2 := GateRule.exact_cut hL R k F.root
  rw [F.ratio_eq_cprod fun i => (F.cut i).zone_left, F.ratio_eq_cprod F.zone_right, F.amp_cut] at h2
  exact h2

/-! #### The transport of changes -/

/-- **The matrix of the transport as a list of gates.** It consists of the gates of the ratios of the left
rule, the gates `T i`, the inverse left gates of the amplitude after the cuts, the gates `lS` for the initial
root, and the right gates of the amplitude after the cuts. -/
def frameList (_ : CutFamily L R k C₀) (T : I → Gate V q) (lS : List (Gate V q)) : List (Gate V q) :=
  L.ratioList k (k.cut (univ.biUnion C₀)) (univ.biUnion C₀) ++ (univ : Finset I).toList.map T ++
    ((σ.order.reverse.map fun a => (L.gate (k.cut (univ.biUnion C₀)) a).symm) ++ lS ++
      σ.order.map (R.gate (k.cut (univ.biUnion C₀))))

theorem frame_eq_gprod (hL : L.IsUnitary) (T : I → Gate V q) {lS : List (Gate V q)} (hS : k.S₀ = gprod lS) :
    frame F.u (fun i => (T i).op) F.RO F.Rin = gprod (F.frameList T lS) := by
  set k' := k.cut (univ.biUnion C₀) with hk'
  have h1 : (cprod univ F.u)ᴴ = gprod (L.ratioList k k' (univ.biUnion C₀)) := by
    have h2 : cprod univ F.u = L.ratio k' k := (F.ratio_eq_cprod fun i => (F.cut i).zone_left).symm
    rw [h2, (GateRule.gprod_ratioList fun _ h => (Ops.cut_of_notMem h).symm).1, hL.ratio_eq, hL.ratio_eq,
      conjTranspose_mul, conjTranspose_conjTranspose]
  have h2 : F.RO * cprod univ F.Rin = gprod (σ.order.reverse.map fun a => (L.gate k' a).symm) * gprod lS *
      gprod (σ.order.map (R.gate k')) := by
    have h3 : k'.S₀ = k.S₀ := congrArg gibbsRoot (k.K₀_cut F.root)
    rw [← F.amp_cut, GateRule.amp, hL.prod_conjTranspose, h3, hS, gprod_map_symm, List.reverse_reverse]
    rfl
  have h3 : cprod univ (fun i => (T i).op) = gprod ((univ : Finset I).toList.map T) := by
    rw [gprod, List.map_map]; rfl
  rw [frame, h1, h2, h3, frameList, gprod_append, gprod_append, gprod_append, gprod_append]

/-- **The transport of changes**, the hypothesis `transport` of `CutFamily.pass`, from the cone and the costs
of the gates in the list. -/
theorem transport_of_costs (hL : L.IsUnitary) {T : I → Gate V q} {lS : List (Gate V q)}
    (hS : k.S₀ = gprod lS) {i : I} {Z : Finset V}
    (hZ : cone (F.frameList T lS).reverse (F.cut i).W ⊆ Z) {c : Gate V q → ℝ}
    (hc : ∀ g ∈ hit (F.frameList T lS).reverse (F.cut i).W, g.CostLE (c g)) {Λ₂ : ℝ}
    (hΛ : 2 * ((hit (F.frameList T lS).reverse (F.cut i).W).map c).sum ≤ Λ₂) {B : Op V q}
    (hB : SupportedOn (F.cut i).W B) :
    SupportedOn Z (frame F.u (fun i => (T i).op) F.RO F.Rin * B *
        (frame F.u (fun i => (T i).op) F.RO F.Rin)⁻¹) ∧
      ‖frame F.u (fun i => (T i).op) F.RO F.Rin * B * (frame F.u (fun i => (T i).op) F.RO F.Rin)⁻¹‖ ≤
        Real.exp Λ₂ * ‖B‖ :=
  transport_of_gprod (F.frame_eq_gprod hL T hS) hZ hc hΛ hB

/-! #### One cut after all cuts -/

/-- The regions of the cut `i` for the operators in which the other cuts are made. -/
def deleted (i : I) : CutRegions L R (k.cut (F.others i)) (C₀ i) := (F.cut i).delete (F.others i)

theorem cut_cut (i : I) : (k.cut (F.others i)).cut (C₀ i) = k.cut (univ.biUnion C₀) := by
  rw [Ops.cut_cut, F.union_others]

theorem inner_deleted (i : I) : L.amp R (F.deleted i).inner = F.Rin i :=
  F.amp_keep_others i _ fun _ h1 h2 => h1.2 (h2.mono_right subset_union_right)

/-- **Eq. (251)** for the outer edges of the band of the cut `i`, after all cuts. -/
theorem exact_edges (hL : L.IsUnitary) (i : I) : (F.cut i).edgeU.prod * L.amp R (k.cut (univ.biUnion C₀)) =
    L.amp R (F.cut i).bandOut * L.amp R (F.cut i).bandInn * (F.deleted i).far.prod *
      (F.cut i).edgeG.gate.op := by
  set D := F.cut i
  have hP : D.P ⊆ D.W ∪ D.N := D.band_subset.trans subset_union_left
  have h1 := (F.deleted i).exact_edges hL
  have b1 : L.amp R (F.deleted i).bandOut = L.amp R D.bandOut :=
    F.amp_keep_others i _ fun _ h1 h2 => h1.2.1 (h2.mono_right hP)
  have b2 : L.amp R (F.deleted i).bandInn = L.amp R D.bandInn :=
    F.amp_keep_others i _ fun _ h1 h2 => h1.2.1 (h2.mono_right hP)
  -- the ratios at the outer edges
  have key : ∀ {R' : GateRule σ q} {C : Finset ι}, (∀ j, R'.zone (C₀ j) ⊆ (F.cut j).W) → R'.zone C ⊆ D.W →
      R'.ratio (((k.cut (F.others i)).cut (C₀ i)).cut C) ((k.cut (F.others i)).cut (C₀ i)) =
        R'.ratio ((k.cut (C₀ i)).cut C) (k.cut (C₀ i)) := fun {R' C} hz hC =>
    GateRule.ratio_cut_congr fun a ha c hc => Ops.cut_apply_congr (F.others_apply hz hC a ha c hc) _
  have u1 : (F.deleted i).edgeU.prod = D.edgeU.prod := congrArg₂ (· * ·)
    (key (fun j => (F.cut j).zone_left) (D.zone_left_out.trans sdiff_subset))
    (key (fun j => (F.cut j).zone_left) (D.zone_left_inn.trans (sdiff_subset.trans inter_subset_left)))
  have g1 : (F.deleted i).edgeG.gate.op = D.edgeG.gate.op := congrArg₂ (· * ·)
    ((F.deleted i).gprod_gatesOut.trans ((key F.zone_right (D.zone_right_out.trans sdiff_subset)).trans
      D.gprod_gatesOut.symm))
    ((F.deleted i).gprod_gatesInn.trans ((key F.zone_right (D.zone_right_inn.trans
      (sdiff_subset.trans inter_subset_left))).trans D.gprod_gatesInn.symm))
  rw [b1, b2, u1, g1, F.cut_cut] at h1
  exact h1

variable [NeZero q] (hL : L.IsUnitary)

/-- **The cut `i` in the form of Proposition 10, for the amplitude after all cuts.** Only the exterior
amplitude differs from the data `(F.cut i).linkedCut` for the cut `i` alone. In particular the weight `Q` and
the density `m` are the same. -/
def linkedCut (i : I) : LinkedCut V q := ((F.cut i).linkedCut hL).withExterior (L.amp R (F.deleted i).outer)
  (F.deleted i).far (F.deleted i).amp_cut.2.1 (by
    have h1 := (F.deleted i).amp_cut.1
    rw [F.inner_deleted, F.cut_cut] at h1
    exact h1.symm.trans ((F.cut i).factor_of_edges hL (F.exact_edges hL i)))

theorem linkedCut_G (i : I) : (F.linkedCut hL i).G.op = F.g i := by
  rw [linkedCut, LinkedCut.withExterior_G, AmpCut.linkedCut_G]; rfl

theorem linkedCut_Q (i : I) : (F.linkedCut hL i).Q = ((F.cut i).linkedCut hL).Q :=
  LinkedCut.withExterior_Q _ _ _

theorem linkedCut_m (i : I) : (F.linkedCut hL i).m = ((F.cut i).linkedCut hL).m :=
  LinkedCut.withExterior_m _ _ _

/-- The amplitude after all cuts. -/
theorem linkedCut_R (i : I) : (F.linkedCut hL i).R = F.RO * cprod univ F.Rin := by
  have h1 := (F.deleted i).amp_cut.1
  rw [F.inner_deleted, F.cut_cut, F.amp_cut] at h1
  rw [linkedCut, LinkedCut.withExterior_R, h1]; rfl

variable {F} {ε Λ Λ' T η : ℝ}

/-- **Proposition 10 for all cuts at once.** The hypotheses are those of `AmpCut.exists_linked` for every cut.
The log cost of the physical operation `T' i` is polynomial. -/
theorem exists_linked {e : I → ι → ℝ} (h : ∀ i, (F.cut i).Bounds ε Λ Λ' T) (hq : ∀ i, (F.cut i).Quiet (e i) T)
    (he : ∀ i, ∑ c ∈ (F.cut i).crossing, e i c ≤ ε) (hs : linkedErr ε Λ Λ' T ≤ 1) :
    ∃ T' D' κ : I → Gate V q, (∀ i, (F.linkedCut hL i).Linked (T' i) (D' i) (κ i) (linkedErr ε Λ Λ' T) Λ) ∧
      ∀ i, (T' i).CostLE (1 + 6 * Λ + Λ') := by
  haveI : Nonempty (Word V q) := ⟨fun _ => 0⟩
  have hE : ∀ i, (F.linkedCut hL i).Estimates ε Λ Λ' T := fun i =>
    (AmpCut.estimates hL (h i) (hq i) (he i) hs).withExterior
  choose T' D' κ hl using fun i => linked_cut (F.linkedCut hL i) (hE i) hs
  exact ⟨T', D', κ, hl, fun i => ((hl i).costs (h i).cost_gates.nonneg).1.mono (by
    linarith [(hE i).norm_bounds.2.2.1])⟩

omit [NeZero q] in
/-- **Proposition 10 for all cuts at once, on the torus.** The atoms with `ord c` are terms of an interaction
`H`, one for every support, and the others are large terms of arbitrary norm. The remaining hypotheses are the
bounds for every cut, and the data `CoreHam.QuietData` for the atoms across the edges of the narrow bands. -/
theorem exists_linked_of_atoms {L₀ r₀ : ℕ} [NeZero L₀] [NeZero q] {ι : Type*} [DecidableEq ι]
    {σ : Schedule (Site L₀) ι} {L R : GateRule σ q} {k : σ.Ops q} {C₀ : I → Finset ι} {F : CutFamily L R k C₀}
    (hL : L.IsUnitary) {b : ℝ} {H : Interaction L₀ q r₀ b} {ord : ι → Prop}
    (hk : ∀ c ∈ σ.atoms, ord c → k c ≠ 0 → k c = H.term (σ.S c))
    (hS : ∀ c ∈ σ.atoms, ∀ c' ∈ σ.atoms, ord c → ord c' → k c ≠ 0 → k c' ≠ 0 → σ.S c = σ.S c' → c = c')
    (h : ∀ i, (F.cut i).Bounds ε Λ Λ' T) {l₀ : I → ι → ℕ}
    (hq : ∀ i, ∀ c ∈ (F.cut i).crossing, k c ≠ 0 → (CoreHam.ofAtoms H k (F.cut i).openAtoms ord).QuietData
      (F.cut i).P (F.cut i).allGates T (σ.S c) (l₀ i c))
    (he : ∀ i, ∑ c ∈ (F.cut i).crossing,
      ‖k c‖ * Real.exp (-(quietRate r₀ * l₀ i c * Real.log (l₀ i c))) ≤ ε)
    (hs : linkedErr ε Λ Λ' T ≤ 1) : ∃ T' D' κ : I → Gate (Site L₀) q,
      (∀ i, (F.linkedCut hL i).Linked (T' i) (D' i) (κ i) (linkedErr ε Λ Λ' T) Λ) ∧
        ∀ i, (T' i).CostLE (1 + 6 * Λ + Λ') :=
  exists_linked hL h (fun i => by
    have h1 : ∀ c ∈ (F.cut i).openAtoms, c ∈ σ.atoms := fun c hc =>
      ((F.cut i).mem_bandAtoms.mp (mem_filter.mp hc).1).1
    obtain ⟨e1, e2, e3⟩ := (F.cut i).openHam_ofAtoms (H := H) (ord := ord) (fun c hc => hk c (h1 c hc))
      fun c hc c' hc' => hS c (h1 c hc) c' (h1 c' hc')
    exact (F.cut i).quiet_of_lines e1 e2 e3 (hq i)) he hs

/-! #### One pass of the assembly -/

/-- **One pass of the assembly from Proposition 10 for every cut.** The amplitude is `L.amp R k`, and the
gates `T i` and `κ i` are those of `CutFamily.exists_linked`. This gives the fields `cut` and `linked`, all
supports, the unitarity of the cut rotations, the invertibility and the disjointness of the cuts. The
remaining data are
* the references `S i` with their supports and the relative orders, see `CutFamily.order`,
* the regions `cone i`, their colors, and the transport of changes from the neighborhood of the cut to the
  cone, see `CutFamily.transport_of_costs`. -/
def pass {T D κ : I → Gate V q} (h : ∀ i, (F.linkedCut hL i).Linked (T i) (D i) (κ i) η Λ)
    {δ Λ' : ℝ} {c : ℕ} (S : I → Op V q) (cone : I → Finset V) (color : I → Fin c)
    (supp_S : ∀ i, SupportedOn ((F.cut i).W \ (F.cut i).N) (S i))
    (order_le : ∀ i, ((1 - δ : ℝ) : ℂ) • S i ≤ (κ i).op * (κ i).opᴴ)
    (le_order : ∀ i, (κ i).op * (κ i).opᴴ ≤ ((1 + δ : ℝ) : ℂ) • S i)
    (zone_subset : ∀ i, (F.cut i).W ⊆ cone i)
    (cone_disjoint : ∀ i j, i ≠ j → color i = color j → Disjoint (cone i) (cone j))
    (transport : ∀ i (B : Op V q), SupportedOn (F.cut i).W B →
      SupportedOn (cone i) (frame F.u (fun i => (T i).op) F.RO F.Rin * B *
          (frame F.u (fun i => (T i).op) F.RO F.Rin)⁻¹) ∧
        ‖frame F.u (fun i => (T i).op) F.RO F.Rin * B * (frame F.u (fun i => (T i).op) F.RO F.Rin)⁻¹‖ ≤
          Real.exp Λ' * ‖B‖) : CutPass V q I δ Λ' c where
  A := L.amp R k
  N i := (F.cut i).N
  zone i := (F.cut i).W
  cone := cone
  u := F.u
  g := F.g
  T i := (T i).op
  K i := (κ i).op
  S := S
  RO := F.RO
  Rin := F.Rin
  color := color
  disjoint := F.disjoint
  zone_subset := zone_subset
  cone_disjoint := cone_disjoint
  supp_u i := (F.cut i).supp_ratio.1
  unitary_u i := hL.ratio_mem _ _
  supp_g i := (R.supportedOn_ratio_cut k (C₀ i)).1.mono (F.zone_right i)
  isUnit_g i := LinkedOperations.isUnit_of_mul (R.ratio_mul_symm k (k.cut (C₀ i)))
  supp_T i := (h i).supportedOn_T
  isUnit_T i := LinkedCutAux.isUnit_op (T i)
  supp_K i := (h i).supportedOn_κ
  supp_S := supp_S
  supp_RO := F.supp_RO
  isUnit_RO := isUnit_amp hL R F.outer
  supp_Rin := F.supp_Rin
  isUnit_Rin i := isUnit_amp hL R (F.cut i).inner
  cut := F.exact hL
  linked i := by
    have h1 := (h i).linked
    rwa [F.linkedCut_R, F.linkedCut_G] at h1
  order_le := order_le
  le_order := le_order
  transport := transport

variable {hL}

/-- **The relative orders**, Eq. (237). If the reference `S i` agrees with the outside weight of the cut `i`
up to the relative error `δ`, then `κ i (κ i)†` agrees with `S i` up to `2 (η + δ)`. -/
theorem order {T D κ : I → Gate V q} (h : ∀ i, (F.linkedCut hL i).Linked (T i) (D i) (κ i) η Λ) {δ : ℝ}
    (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hηδ : η + δ ≤ 1 / 2) {S : I → Op V q}
    (h₁ : ∀ i, ((1 - δ : ℝ) : ℂ) • ((F.cut i).linkedCut hL).Q ≤ S i)
    (h₂ : ∀ i, S i ≤ ((1 + δ : ℝ) : ℂ) • ((F.cut i).linkedCut hL).Q) (i : I) :
    ((1 - 2 * (η + δ) : ℝ) : ℂ) • S i ≤ (κ i).op * (κ i).opᴴ ∧
      (κ i).op * (κ i).opᴴ ≤ ((1 + 2 * (η + δ) : ℝ) : ℂ) • S i :=
  (h i).order_reference hη hδ hηδ (by rw [F.linkedCut_Q]; exact h₁ i) (by rw [F.linkedCut_Q]; exact h₂ i)

/-- **The insertion of the inside of a cut**, the hypothesis `fresh` of the two passes. The set `G` consists
of the temporary sites, and `M` of the maximally mixed ones. A bound for the density `m` is
`AmpCut.norm_m_le`. The four equations hold by definition for `P = F.pass …`. -/
theorem fresh {δ Λ' : ℝ} {c : ℕ} {P : CutPass V q I δ Λ' c} {i : I} {T D κ : Gate V q}
    (h : (F.linkedCut hL i).Linked T D κ η Λ) (hN : P.N i = (F.cut i).N) (hW : P.zone i = (F.cut i).W)
    (hT : P.T i = T.op) (hR : P.Rin i = F.Rin i) {G M : Finset V} (hG : G ⊆ (F.cut i).N)
    (hM : M ⊆ (F.cut i).N \ G) {H η' : ℝ} (hm : ‖((F.cut i).linkedCut hL).m‖ ≤ Real.exp (-H))
    (hsmall : η + 32 * Real.exp (4 * Λ) * (((q : ℝ) ^ (#G + #M)) ^ (3 / 2 : ℝ) *
      (q : ℝ) ^ #((F.cut i).W ∩ (F.cut i).N)) * Real.exp (-H / 2) ≤ η') (hη' : η' ≤ 1 / 2) :
    P.Fresh i G M η' := by
  rw [← F.linkedCut_m hL] at hm
  refine ⟨(F.linkedCut hL i).τ, (F.linkedCut hL i).m, H, η, (F.linkedCut hL i).τ_pos.le, ?_, ?_⟩
  · rw [hR]; exact (F.linkedCut hL i).M_mul_adj
  · rw [hN, hW, hT]
    exact h.insertionPatch hG hM hm hsmall hη'

end CutFamily

/-! ### The oriented amplitude -/

/-- **The pieces of the oriented amplitude of Lemma 13.** Keep the terms with `A Z`, and let the nonzero ones
lie in `X`. After the similarity by gates along lines the errors of the regular form of this piece are small.
This gives the hypotheses of `AmpCut.bounds_of_close` for the cuts of `Scales.tiltAmp`, with the data of
`AmpCut.ofPatchwork`. -/
theorem OrientedBase.exists_closeAfter (r₀ M : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) : ∃ (C₀ : ℝ) (c : ℝ), 1 ≤ C₀ ∧ 0 < c ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b) (G : Scales L r₀), G.M = M →
      C₀ * (1 + b) ≤ Real.log G.s → ∀ (A : Finset (Site L) → Prop) [DecidablePred A] {X : Finset (Site L)}
        (hX : ∀ Z ∈ G.schedule.atoms, (G.ops H).keep A Z ≠ 0 → Z ⊆ X) {N : List (Gate (Site L) q)},
        AlongLines N X (κ * (1 + b)) G.s →
          (RegularForm.ofPatchwork (G.work H) G.tiltRule ((G.ops H).keep A) hX).CloseAfter N
            (Real.exp (#(X.image (G.idx 0)) * Real.exp (-c * (G.s * Real.log G.s))) - 1) := by
  obtain ⟨C₀, c, hC₀, hc, h⟩ := oriented_errors r₀ M hκ
  refine ⟨C₀, c, hC₀, hc, ?_⟩
  intro L q _ b H G hM hs A _ X hX N hN
  have e : (G.ops H).keep A = G.ops (H.only A) := (G.ops_only H A).symm
  have h1 := h (H.only A) G hM hs (X := X) (fun Z hZ => by
    refine hX Z ?_ (by rw [e]; exact hZ)
    rcases Nat.eq_zero_or_pos (G.lev Z) with h2 | h2
    · exact mem_atoms_of_mem_root (G.mem_internal.mpr h2)
    · exact mem_atoms_of_mem_order (G.mem_order.mpr ⟨h2, (H.only A).range Z hZ⟩)) hN
  -- the errors of the form are the products of the two lists of layers
  have e1 : ((G.work H).withOps ((G.ops H).keep A)).Z = gprod (gatesOf (G.leftErr (H.only A))) := by
    rw [e, G.gprod_leftErr]; rfl
  have e2 : ((G.work H).withOps ((G.ops H).keep A)).errorOf (G.tiltRule.gate ((G.ops H).keep A)) =
      gprod (gatesOf (G.rightErr (H.only A))) := by
    rw [e, G.gprod_rightErr]; rfl
  have e3 : ((G.work H).withOps ((G.ops H).keep A)).errorOfInv (G.tiltRule.gate ((G.ops H).keep A)) =
      ginv (gatesOf (G.rightErr (H.only A))) := by
    have h2 := ((G.work H).withOps ((G.ops H).keep A)).errorOf_mul_errorOfInv
      (G.tiltRule.gate ((G.ops H).keep A))
    rwa [e2, gprod_mul_eq_iff, Matrix.mul_one] at h2
  intro Y hY
  refine h1 Y ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hY ⊢
  rcases hY with rfl | rfl | rfl | rfl
  · exact Or.inl e2
  · exact Or.inr (Or.inl e3)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e1))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (congrArg conjTranspose e1)))))

end GibbsDepth
