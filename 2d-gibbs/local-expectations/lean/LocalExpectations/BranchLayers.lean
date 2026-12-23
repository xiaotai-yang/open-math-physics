import LocalExpectations.BranchVector
import LocalExpectations.GateFamilies
import LocalExpectations.SameOn

/-!
# The gates of a branch vector are local functions of the data

`Pattern.exists_layers` prepares the vector of a label pattern by local gates. This file makes the choice of
the gates local: the gate at a place of the mesh depends only on the Hamiltonian and on the labels near this
place. So the gates can be read from tables.

**The gates.** A place `p` is a junction or an edge of the mesh, and `BranchLayer c₁ c₂` is the list of the
`c₁ + c₂ + 6` layers. `Pattern.slot l p` is the gate of the layer `l` at the place `p`. It is the identity
with the empty support if the pattern has no gate there. So the list of all places is the same for all
patterns.
* The gates of the insertions are chosen as a function of the operator `u† T R_in` at the cut and of the
  regions, `insertionGates`.
* The source is a product over the parts of the labelling. Its factor on one part is unique up to a number,
  and it is chosen as a function of the set of all possible factors, `factorOn`. So the branch vector is
  reproduced up to a number, which does not matter for expectations.
* A transported change gets the smallest support, which depends only on the operator, `BranchLayers.tight`.

**Main results**
* `Pattern.exists_vector_eq_slotLayers`: the gates at all places prepare the branch vector, up to a number.
  `Pattern.disjoint_slotLayer`, `Pattern.slot_diam`, `Pattern.slot_supp`, `Pattern.slot_unitary_or_small`:
  properties of the gates.
* `Pattern.slot_congr`: **locality**. Let two branches be given, with different Hamiltonians, exceptional
  sets, replacements and patterns. If their data agree near the place `p` (`Pattern.SameNear`), then their
  gates at `p` are equal. A transported change is `A (K⁻¹ F K) A⁻¹` with the amplitude `A` of the pass
  (`conj_X_eq`). The amplitude with opened disks and the source are the base amplitude times operators on the
  regions of the cuts (`Pattern.sameOn_corridorAmp`, `Pattern.sameOn_source`), so the calculus of
  `SameOn.lean` applies.
* `exists_gateFams`, `exists_layerFam`: for a family of branches whose data are local functions of the input
  bits, the gates are families of gates that are read from tables. `BranchTables.lean` applies this to the
  measurement.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset GibbsDepth GibbsDepth.Assembly
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace LocalExpectations
open BranchVector BranchLayers

namespace BranchLayers

/-! ### Gates with the smallest support -/

section Tight
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {A : Op V q} {Z : Finset V} {g g' : Gate V q}

open scoped Classical in
/-- The spins on which an operator does not act as the identity. -/
def minSupp (A : Op V q) : Finset V := univ.filter fun x => ¬ SupportedOn {x}ᶜ A

theorem mem_minSupp {x : V} : x ∈ minSupp A ↔ ¬ SupportedOn {x}ᶜ A := by simp [minSupp]

theorem minSupp_subset (h : SupportedOn Z A) : minSupp A ⊆ Z := fun x hx => by
  by_contra hxZ
  exact mem_minSupp.mp hx (h.mono fun y hy => mem_compl.mpr fun h' => hxZ (mem_singleton.mp h' ▸ hy))

theorem supportedOn_minSupp (A : Op V q) : SupportedOn (minSupp A) A := by
  classical
  have key : ∀ s : Finset V, (∀ x ∈ s, SupportedOn {x}ᶜ A) → SupportedOn sᶜ A := fun s => by
    induction s using Finset.induction_on with
    | empty => intro _; rw [compl_empty]; exact SupportedOn.univ A
    | insert x s _ ih =>
      intro h
      have h₁ := (h x (mem_insert_self x s)).inter (ih fun y hy => h y (mem_insert_of_mem hy))
      rwa [← compl_union, ← insert_eq] at h₁
  have h := key (minSupp A)ᶜ fun x hx => not_not.mp fun h => mem_compl.mp hx (mem_minSupp.mpr h)
  rwa [compl_compl] at h

/-- The same gate with the smallest support. It depends only on the operator. -/
def tight (g : Gate V q) : Gate V q where
  supp := minSupp g.op
  op := g.op
  inv := g.inv
  supp_op := supportedOn_minSupp g.op
  supp_inv := (supportedOn_minSupp g.op).of_mul_eq_one g.op_inv
  op_inv := g.op_inv
  inv_op := g.inv_op

theorem tight_supp_subset (g : Gate V q) : (tight g).supp ⊆ g.supp := minSupp_subset g.supp_op

theorem tight_congr (h : g.op = g'.op) : tight g = tight g' :=
  Gate.ext (congrArg minSupp h) h (Gate.inv_eq_of_op_eq h)

theorem size_tight (g : Gate V q) : (tight g).size = g.size := rfl

/-- A gate on a set without spins has the empty support. -/
theorem tight_supp_of_number (h : SupportedOn ∅ g.op) : (tight g).supp = ∅ :=
  subset_empty.mp (minSupp_subset h)

end Tight

/-! ### The choice of the gates of an insertion and of a source -/

section Choice
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] {q : ℕ} [NeZero q]
  {ι κ ι' κ' : V ↪ W} {N R Z : Finset V} {B S : Op V q} {η : ℝ}

theorem both_congr (h : ∀ x ∈ Z, ι x = ι' x ∧ κ x = κ' x) : both ι κ Z = both ι' κ' Z := by
  ext y
  rw [mem_both, mem_both]
  exact ⟨fun ⟨x, hx, h'⟩ => ⟨x, hx, by rwa [← (h x hx).1, ← (h x hx).2]⟩,
    fun ⟨x, hx, h'⟩ => ⟨x, hx, by rwa [(h x hx).1, (h x hx).2]⟩⟩

theorem pair_congr (h : ∀ x ∈ Z, ι x = ι' x ∧ κ x = κ' x) : (pair ι κ Z : Op W q) = pair ι' κ' Z := by
  ext i j
  rw [pair_apply, pair_apply, both_congr h]
  refine if_congr (and_congr_right' (and_congr_right' (forall₂_congr fun x hx => ?_))) rfl rfl
  rw [(h x hx).1, (h x hx).2]

/-- The two gates of an insertion: a small change after a unitary gate. -/
def IsInsertion (ι κ : V ↪ W) (N R : Finset V) (B : Op V q) (η : ℝ) (p : Gate W q × Gate W q) : Prop :=
  p.1.supp = both ι κ R ∧ p.2.supp = both ι κ R ∧ p.2.IsUnitary ∧ p.1.size ≤ 6 * η ∧ ∃ τ : ℝ, 0 < τ ∧
    extendOp ι B * (pair ι κ N : Op W q) = (τ : ℂ) • (p.1.op * p.2.op * Insertion.blank (both ι κ N) 0)

/-- The two gates of an insertion, chosen as a function of the operator and of the sets. -/
def insertionGates (ι κ : V ↪ W) (N R : Finset V) (B : Op V q) (η : ℝ) : Gate W q × Gate W q :=
  @Classical.epsilon _ ⟨(Gate.idle ∅, Gate.idle ∅)⟩ (IsInsertion ι κ N R B η)

theorem isInsertion_gates (h : ∃ p, IsInsertion ι κ N R B η p) :
    IsInsertion ι κ N R B η (insertionGates ι κ N R B η) := Classical.epsilon_spec h

theorem isInsertion_congr {p : Gate W q × Gate W q} (h : ∀ x ∈ R, ι x = ι' x ∧ κ x = κ' x) (hN : N ⊆ R)
    (hB : SupportedOn R B) (hp : IsInsertion ι κ N R B η p) : IsInsertion ι' κ' N R B η p := by
  have hN' : ∀ x ∈ N, ι x = ι' x ∧ κ x = κ' x := fun x hx => h x (hN hx)
  rwa [IsInsertion, both_congr h, both_congr hN', pair_congr hN',
    extendOp_congr (fun x hx => (h x hx).1) hB] at hp

/-- The unitary gate of a source. -/
def IsSourceGate (ι κ : V ↪ W) (Z : Finset V) (f : Op V q) (w : Gate W q) : Prop :=
  w.supp = both ι κ Z ∧ w.IsUnitary ∧ ∃ τ : ℝ, 0 < τ ∧
    extendOp ι f * (pair ι κ Z : Op W q) = (τ : ℂ) • (w.op * Insertion.blank (both ι κ Z) 0)

/-- The factor of `S` on `Z`, chosen as a function of the set of all factors. -/
def factorOn (S : Op V q) (Z : Finset V) : Op V q := Classical.epsilon (IsFactor S Z)

theorem isFactor_factorOn {f : Op V q} (h : IsFactor S Z f) : IsFactor S Z (factorOn S Z) :=
  Classical.epsilon_spec ⟨f, h⟩

theorem factorOn_congr {S' : Op V q} {W' : Finset V} (h : SameOn S S' Z W') : factorOn S Z = factorOn S' Z :=
  congrArg Classical.epsilon (funext fun _ => propext h.isFactor_iff)

/-- The gate of the source `f`, chosen as a function of the operator and of the set. -/
def sourceGate (ι κ : V ↪ W) (Z : Finset V) (f : Op V q) : Gate W q :=
  @Classical.epsilon _ ⟨Gate.idle ∅⟩ (IsSourceGate ι κ Z f)

theorem isSourceGate_gate {f : Op V q} (h : ∃ w, IsSourceGate ι κ Z f w) :
    IsSourceGate ι κ Z f (sourceGate ι κ Z f) := Classical.epsilon_spec h

theorem isSourceGate_congr {f : Op V q} {w : Gate W q} (h : ∀ x ∈ Z, ι x = ι' x ∧ κ x = κ' x)
    (hf : SupportedOn Z f) (hw : IsSourceGate ι κ Z f w) : IsSourceGate ι' κ' Z f w := by
  rwa [IsSourceGate, both_congr h, pair_congr h, extendOp_congr (fun x hx => (h x hx).1) hf] at hw

end Choice

/-! ### Rows of chosen gates -/

section Rows
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] {q : ℕ} [NeZero q]
  {ι κ : V ↪ W} {I : Type*} [DecidableEq I] [Fintype I] {η : ℝ}

/-- A row of insertions with given gates. -/
theorem insertion_row {δ Λ : ℝ} {c : ℕ} {P : CutPass V q I δ Λ c} (hd : ∀ x y, ι x ≠ κ y) (s : Finset I)
    {g : I → Gate W q × Gate W q}
    (h : ∀ i, IsInsertion ι κ (P.N i) (P.region i) ((P.u i)ᴴ * P.T i * P.Rin i) η (g i)) :
    ∃ τ : ℝ, 0 < τ ∧ extendOp ι (P.outer s * cprod s P.Rin) * (pair ι κ (s.biUnion P.N) : Op W q) =
      (τ : ℂ) • (gprod (s.toList.map fun i => (g i).1) * gprod (s.toList.map fun i => (g i).2) *
        Insertion.blank (both ι κ (s.biUnion P.N)) 0) := by
  choose hb hw hwu hbs τ hτ heq using h
  have hreg := disjoint_both_family (ι := ι) (κ := κ) hd (CutPass.disjoint_region (P := P))
  have hu : ∀ i, SupportedOn (P.region i) (P.u i)ᴴ := fun i =>
    (P.supp_u i).conjTranspose.mono (CutPass.zone_subset_region i)
  have hT : ∀ i, SupportedOn (P.region i) (P.T i) := fun i => (P.supp_T i).mono (CutPass.zone_subset_region i)
  have hRs : ∀ i, SupportedOn (P.region i) (P.Rin i) := fun i =>
    (P.supp_Rin i).mono (CutPass.N_subset_region i)
  have hr := CutPass.disjoint_region (P := P)
  have hX : ∀ i, SupportedOn (P.region i) ((P.u i)ᴴ * P.T i * P.Rin i) := fun i =>
    ((hu i).mul (hT i)).mul (hRs i)
  have e1 : P.outer s * cprod s P.Rin = cprod s fun i => (P.u i)ᴴ * P.T i * P.Rin i := by
    rw [CutPass.outer, conjTranspose_cprod CutPass.comm_u,
      cprod_mul (commute_of_supp hr (fun i => (hu i).mul (hT i)) fun i => (hu i).mul (hT i))
        (commute_of_supp hr hRs hRs) (commute_of_supp hr (fun i => (hu i).mul (hT i)) hRs),
      cprod_mul (commute_of_supp hr hu hu) (commute_of_supp hr hT hT) (commute_of_supp hr hu hT)]
  refine ⟨∏ i ∈ s, τ i, prod_pos fun i _ => hτ i, ?_⟩
  rw [e1, extendOp_cprod, pair_biUnion hd (CutPass.disjoint_N (P := P)), blank_biUnion hd
    (CutPass.disjoint_N (P := P)), gprod_toList, gprod_toList]
  exact cprod_local hreg (fun i => supportedOn_extend_both (hX i))
    (fun i => supportedOn_pair.mono (both_mono (CutPass.N_subset_region i))) (fun i => hb i ▸ (g i).1.supp_op)
    (fun i => hw i ▸ (g i).2.supp_op)
    (fun i => (Insertion.supportedOn_blank _ 0).mono (both_mono (CutPass.N_subset_region i))) fun i _ => heq i

/-- A row of sources with given gates. -/
theorem source_row (hd : ∀ x y, ι x ≠ κ y) {Dc : I → Finset V} (hD : ∀ i j, i ≠ j → Disjoint (Dc i) (Dc j))
    {f : I → Op V q} (hf : ∀ i, SupportedOn (Dc i) (f i)) {w : I → Gate W q}
    (h : ∀ i, IsSourceGate ι κ (Dc i) (f i) (w i)) :
    ∃ τ : ℝ, 0 < τ ∧ extendOp ι (cprod univ f) * (pair ι κ (univ.biUnion Dc) : Op W q) =
      (τ : ℂ) • (gprod ((univ : Finset I).toList.map w) *
        Insertion.blank (both ι κ (univ.biUnion Dc)) 0) := by
  choose hw hwu τ hτ heq using h
  refine ⟨∏ i, τ i, prod_pos fun i _ => hτ i, ?_⟩
  rw [extendOp_cprod, pair_biUnion hd hD, blank_biUnion hd hD, gprod_toList]
  have h1 := cprod_local (s := univ) (τ := τ) (disjoint_both_family (ι := ι) (κ := κ) hd hD)
    (fun i => supportedOn_extend_both (hf i)) (fun i => supportedOn_pair) (b := fun _ => 1)
    (fun i => SupportedOn.one _) (w := fun i => (w i).op) (fun i => hw i ▸ (w i).supp_op)
    (k := fun i => Insertion.blank (both ι κ (Dc i)) 0) (fun i => Insertion.supportedOn_blank _ 0)
    fun i _ => by
      rw [Matrix.one_mul]; exact heq i
  rwa [cprod_one, Matrix.one_mul] at h1

/-- One factor of a product over disjoint sets. -/
theorem isFactor_cprod {Dc : I → Finset V} (hD : ∀ i j, i ≠ j → Disjoint (Dc i) (Dc j)) {f : I → Op V q}
    (hf : ∀ i, SupportedOn (Dc i) (f i)) (hu : ∀ i, IsUnit (f i)) (i : I) :
    IsFactor (cprod univ f) (Dc i) (f i) := by
  refine ⟨hf i, hu i, cprod (univ.erase i) f, supportedOn_cprod fun j hj => (hf j).mono
    (subset_compl_iff_disjoint_right.mpr (hD j i (ne_of_mem_erase hj))), isUnit_cprod fun j _ => hu j, ?_⟩
  rw [← cprod_insert (notMem_erase i univ) (commute_of_supp hD hf hf), insert_erase (mem_univ i)]

end Rows

/-! ### Rows and columns near a set -/

section Near
variable {L : ℕ} [NeZero L] {U Z : Finset (Site L)}

theorem rows_inter {x : Site L} (hx : x ∈ Z) : rows (U ∩ Z) x = rows U x := by
  by_cases h : x ∈ U
  · rw [rows_of_mem h, rows_of_mem (mem_inter.mpr ⟨h, hx⟩)]
  · rw [rows_of_notMem h, rows_of_notMem fun h' => h (mem_inter.mp h').1]

theorem cols_inter {x : Site L} (hx : x ∈ Z) : cols (U ∩ Z) x = cols U x := by
  by_cases h : x ∈ U
  · rw [cols_of_mem h, cols_of_mem (mem_inter.mpr ⟨h, hx⟩)]
  · rw [cols_of_notMem h, cols_of_notMem fun h' => h (mem_inter.mp h').1]

end Near

/-! ### Gates on the rows of the opened disks -/

section RowGate
variable {L : ℕ} [NeZero L] {q : ℕ} [NeZero q] {U U' : Finset (Site L)} {g g' : Gate (Site L) q}

/-- A gate on the rows, with the smallest support. At the sites of `U` the rows are registers, and at all
other sites they are physical spins. The gate depends only on the part of `U` in its support. -/
def rowGate (U : Finset (Site L)) (g : Gate (Site L) q) : Gate (Spins L) q :=
  extendGate (rows (U ∩ (tight g).supp)) (tight g)

theorem rowGate_op (U : Finset (Site L)) (g : Gate (Site L) q) : (rowGate U g).op = extendOp (rows U) g.op :=
  extendOp_congr (fun _ hx => rows_inter hx) (tight g).supp_op

theorem rowGate_supp_subset (U : Finset (Site L)) (g : Gate (Site L) q) :
    (rowGate U g).supp ⊆ g.supp.map (rows U) := fun y hy => by
  obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
  rw [rows_inter hx]
  exact mem_map_of_mem _ (tight_supp_subset g hx)

theorem rowGate_congr (h : g.op = g'.op) (hU : U ∩ (tight g).supp = U' ∩ (tight g).supp) :
    rowGate U g = rowGate U' g' := by
  rw [rowGate, rowGate, ← tight_congr h, hU]

end RowGate
/-! ### One pass of cuts in terms of its amplitude -/

section Pass
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {I : Type*} [Fintype I] [DecidableEq I]
  {δ Λ : ℝ} {c : ℕ} {P : CutPass V q I δ Λ c}

theorem isUnit_amp : IsUnit P.A := by
  rw [amp_eq]
  exact CutPass.isUnit_X.mul (isUnit_cprod fun i _ => isUnit_K i)

/-- **A transported change in terms of the amplitude**, `X F X⁻¹ = A (K⁻¹ F K) A⁻¹`. -/
theorem conj_X_eq (i : I) {F : Op V q} (hF : SupportedOn (P.zone i) F) :
    P.X * F * P.X⁻¹ = P.A * ((P.K i)⁻¹ * F * P.K i) * P.A⁻¹ := by
  have hz := CutPass.disjoint_zone (P := P)
  set M := cprod (univ.erase i) P.K with hM
  have hMs : SupportedOn (P.zone i)ᶜ M := supportedOn_cprod fun j hj => (P.supp_K j).mono
    (subset_compl_iff_disjoint_right.mpr (hz j i (ne_of_mem_erase hj)))
  have hMu : IsUnit M := isUnit_cprod fun j _ => isUnit_K j
  have hA : P.A = P.X * (P.K i * M) := by
    rw [amp_eq, hM, ← cprod_insert (notMem_erase i univ) (commute_of_supp hz P.supp_K P.supp_K),
      insert_erase (mem_univ i)]
  set G := (P.K i)⁻¹ * F * P.K i with hG
  have hGs : SupportedOn (P.zone i) G := ((P.supp_K i).inv.mul hF).mul (P.supp_K i)
  have e₁ : M * G * M⁻¹ = G := by
    rw [hMs.mul_comm hGs disjoint_compl_left, Matrix.mul_assoc, mul_inv_of_isUnit hMu, Matrix.mul_one]
  have e₂ : P.K i * G * (P.K i)⁻¹ = F := by
    calc P.K i * G * (P.K i)⁻¹ = P.K i * (P.K i)⁻¹ * F * (P.K i * (P.K i)⁻¹) := by
          rw [hG]; simp only [Matrix.mul_assoc]
      _ = F := by rw [mul_inv_of_isUnit (isUnit_K i), Matrix.one_mul, Matrix.mul_one]
  symm
  calc P.A * G * P.A⁻¹ = P.X * (P.K i * (M * G * M⁻¹) * (P.K i)⁻¹) * P.X⁻¹ := by
        rw [hA, Matrix.mul_inv_rev, Matrix.mul_inv_rev]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [e₁, e₂]

theorem cprod_mul_cprod_inv {Z : I → Finset V} (hZ : ∀ i j, i ≠ j → Disjoint (Z i) (Z j)) {f : I → Op V q}
    (hf : ∀ i, SupportedOn (Z i) (f i)) (hu : ∀ i, IsUnit (f i)) (s : Finset I) :
    cprod s f * cprod s (fun i => (f i)⁻¹) = 1 := by
  have hf' : ∀ i, SupportedOn (Z i) (f i)⁻¹ := fun i => (hf i).inv
  rw [← cprod_mul (commute_of_supp hZ hf hf) (commute_of_supp hZ hf' hf') (commute_of_supp hZ hf hf'),
    cprod_congr (g := fun _ => 1) fun i _ => mul_inv_of_isUnit (hu i), cprod_one]

/-- **The outside factor in terms of the amplitude**, from the relation of the cuts. -/
theorem outside_eq_amp (s : Finset I) : P.RO * cprod s P.Rin =
    cprod univ P.u * (P.A * (cprod univ (fun i => (P.g i)⁻¹) * cprod sᶜ fun i => (P.Rin i)⁻¹)) := by
  have h₁ := cprod_mul_cprod_inv (CutPass.disjoint_zone (P := P)) P.supp_g P.isUnit_g univ
  have h₂ := cprod_mul_cprod_inv (CutPass.disjoint_N (P := P)) P.supp_Rin P.isUnit_Rin sᶜ
  have h₃ : cprod univ P.Rin = cprod s P.Rin * cprod sᶜ P.Rin := by
    rw [cprod_univ_eq s CutPass.comm_Rin]
    exact (commute_cprod_cprod fun i hi j hj => CutPass.comm_Rin (P := P) i j fun e =>
      mem_compl.mp hi (e ▸ hj)).eq
  symm
  calc cprod univ P.u * (P.A * (cprod univ (fun i => (P.g i)⁻¹) * cprod sᶜ fun i => (P.Rin i)⁻¹))
      = cprod univ P.u * P.A * cprod univ (fun i => (P.g i)⁻¹) * cprod sᶜ (fun i => (P.Rin i)⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = P.RO * cprod univ P.Rin * (cprod univ P.g * cprod univ (fun i => (P.g i)⁻¹)) *
          cprod sᶜ (fun i => (P.Rin i)⁻¹) := by rw [P.cut]; simp only [Matrix.mul_assoc]
    _ = P.RO * cprod s P.Rin * (cprod sᶜ P.Rin * cprod sᶜ (fun i => (P.Rin i)⁻¹)) := by
        rw [h₁, Matrix.mul_one, h₃]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [h₂, Matrix.mul_one]

theorem isUnit_of_cprod {s : Finset I} {f : I → Op V q} (h : IsUnit (cprod s f)) {i : I} (hi : i ∈ s) :
    IsUnit (f i) := by
  rw [isUnit_iff_isUnit_det, cprod, ← coe_detMonoidHom, map_list_prod, List.map_map] at h
  rw [isUnit_iff_isUnit_det]
  refine isUnit_iff_ne_zero.mpr fun h0 => h.ne_zero (List.prod_eq_zero ?_)
  exact List.mem_map.mpr ⟨i, mem_toList.mpr hi, h0⟩

end Pass

end BranchLayers

section Pattern
variable {L : ℕ} [NeZero L] {q : ℕ} [NeZero q] {n : ℕ} [NeZero n] {sq : Site L → Vtx n} {δ₁ Λ₁ δ₂ Λ₂ η : ℝ}
  {c₁ c₂ ρ : ℕ} {D : DiskPass q sq δ₁ Λ₁ c₁ η ρ} {exc : Finset (Vtx n)} {ξ : ∀ v, D.Ξ v}
  {C : CorridorPass D δ₂ Λ₂ c₂ exc ξ} {ζ₁ ζ₂ : ℝ}

namespace Pattern

/-! ### The gates of a branch, chosen from local data -/

/-- The gates of the insertion of the disk `v`. -/
def diskInsertion (D : DiskPass q sq δ₁ Λ₁ c₁ η ρ) (v : Vtx n) : Gate (Spins L) q × Gate (Spins L) q :=
  insertionGates phys copy (D.N v) (D.region v) ((D.u v)ᴴ * D.T v * D.Rin v) η

/-- The gates of the insertion of the corridor `e`. -/
def corridorInsertion (C : CorridorPass D δ₂ Λ₂ c₂ exc ξ) (e : Tested exc) :
    Gate (Spins L) q × Gate (Spins L) q :=
  insertionGates (rows (opened D exc ∩ C.region e)) (cols (opened D exc ∩ C.region e)) (C.N e) (C.region e)
    ((C.u e)ᴴ * C.T e * C.Rin e) η

/-- The gate of the source of the part `Q`. -/
def partGate (P : Pattern C ζ₁ ζ₂) (Q : Vtx n) : Gate (Spins L) q :=
  sourceGate (rows (opened D exc ∩ P.part Q)) (cols (opened D exc ∩ P.part Q)) (P.part Q)
    (factorOn P.source (P.part Q))

theorem isInsertion_disk (v : Vtx n) : IsInsertion phys copy (D.N v) (D.region v)
    ((D.u v)ᴴ * D.T v * D.Rin v) η (diskInsertion D v) := by
  obtain ⟨τ, b, w, h₁, h₂, h₃, h₄, h₅, h₆⟩ :=
    exists_insertion_gates (ι := phys) (κ := copy) phys_ne_copy (D.fresh v)
  exact isInsertion_gates ⟨(b, w), h₂, h₃, h₄, h₅, τ, h₁, h₆⟩

theorem isInsertion_corridor (e : Tested exc) : IsInsertion (rows (opened D exc)) (cols (opened D exc))
    (C.N e) (C.region e) ((C.u e)ᴴ * C.T e * C.Rin e) η (corridorInsertion C e) := by
  obtain ⟨τ, b, w, h₁, h₂, h₃, h₄, h₅, h₆⟩ :=
    exists_insertion_gates (ι := rows (opened D exc)) (κ := cols (opened D exc)) rows_ne_cols (C.fresh e)
  have hs : SupportedOn (C.region e) ((C.u e)ᴴ * C.T e * C.Rin e) :=
    (((C.supp_u e).conjTranspose.mono (CutPass.zone_subset_region e)).mul
      ((C.supp_T e).mono (CutPass.zone_subset_region e))).mul
        ((C.supp_Rin e).mono (CutPass.N_subset_region e))
  have h : IsInsertion (rows (opened D exc)) (cols (opened D exc)) (C.N e)
    (C.region e) ((C.u e)ᴴ * C.T e * C.Rin e) η (b, w) := ⟨h₂, h₃, h₄, h₅, τ, h₁, h₆⟩
  exact isInsertion_congr (fun x hx => ⟨rows_inter hx, cols_inter hx⟩) (CutPass.N_subset_region e) hs
    (isInsertion_gates ⟨_, isInsertion_congr (fun x hx => ⟨(rows_inter hx).symm, (cols_inter hx).symm⟩)
      (CutPass.N_subset_region e) hs h⟩)

variable (P : Pattern C ζ₁ ζ₂)

theorem isSourceGate_part {Q : Vtx n} (h : ∃ f, IsFactor P.source (P.part Q) f) :
    IsSourceGate (rows (opened D exc)) (cols (opened D exc)) (P.part Q) (factorOn P.source (P.part Q))
      (P.partGate Q) := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨h₁, h₂, -⟩ := isFactor_factorOn hf
  obtain ⟨τ, w, h₃, h₄, h₅, h₆⟩ := exists_source_gate (ι := rows (opened D exc)) (κ := cols (opened D exc))
    rows_ne_cols h₁ h₂
  exact isSourceGate_congr (fun x hx => ⟨rows_inter hx, cols_inter hx⟩) h₁
    (isSourceGate_gate ⟨w, isSourceGate_congr (fun x hx => ⟨(rows_inter hx).symm, (cols_inter hx).symm⟩) h₁
      ⟨h₄, h₅, τ, h₃, h₆⟩⟩)

/-- **The branch vector from given rows of gates.** -/
theorem vector_eq_of_rows {b₁ w₁ : Vtx n → Gate (Spins L) q} {b₂ w₂ : Tested exc → Gate (Spins L) q}
    {w₀ : Vtx n → Gate (Spins L) q} {τ₁ τ₂ τ₀ : ℂ}
    (hb₂ : ∀ e, (b₂ e).supp = both (rows (opened D exc)) (cols (opened D exc)) (C.region e))
    (hw₂ : ∀ e, (w₂ e).supp = both (rows (opened D exc)) (cols (opened D exc)) (C.region e))
    (hw₀ : ∀ Q, (w₀ Q).supp = both (rows (opened D exc)) (cols (opened D exc)) (P.part Q))
    (e₁ : extendOp phys (D.outer excᶜ * cprod excᶜ D.Rin) *
      (pair phys copy (replaced D exc) : Op (Spins L) q) =
        τ₁ • (gprod (excᶜ.toList.map b₁) * gprod (excᶜ.toList.map w₁) *
          Insertion.blank (both phys copy (replaced D exc)) 0))
    (e₂ : extendOp (rows (opened D exc)) (C.outer P.exc₂ᶜ * cprod P.exc₂ᶜ C.Rin) *
      (pair (rows (opened D exc)) (cols (opened D exc)) (P.exc₂ᶜ.biUnion C.N) : Op (Spins L) q) =
        τ₂ • (gprod (P.exc₂ᶜ.toList.map b₂) * gprod (P.exc₂ᶜ.toList.map w₂) *
          Insertion.blank (both (rows (opened D exc)) (cols (opened D exc)) (P.exc₂ᶜ.biUnion C.N)) 0))
    (e₀ : extendOp (rows (opened D exc)) P.source *
      (pair (rows (opened D exc)) (cols (opened D exc)) P.freeᶜ : Op (Spins L) q) =
        τ₀ • (gprod ((univ : Finset (Vtx n)).toList.map w₀) *
          Insertion.blank (both (rows (opened D exc)) (cols (opened D exc)) P.freeᶜ) 0)) :
    P.vector = (τ₁ * τ₂ * τ₀) • (gprod (P.layers b₁ w₁ b₂ w₂ w₀).flatten *ᵥ Pi.single 0 1) := by
  set U := opened D exc with hU
  have hopen : ∀ {Z : Finset (Site L)}, Z ⊆ (replaced D exc \ U)ᶜ →
      Disjoint (both phys copy (replaced D exc)) (both (rows U) (cols U) Z) := fun hZ =>
    disjoint_inside_opened.mono_right (both_mono hZ)
  have hg₀ : SupportedOn (both (rows U) (cols U) P.freeᶜ)
      (gprod ((univ : Finset (Vtx n)).toList.map w₀)) := by
    refine supportedOn_gprod fun g hg => ?_
    obtain ⟨Q, -, rfl⟩ := List.mem_map.mp hg
    rw [hw₀ Q]
    exact both_mono (P.biUnion_part ▸ subset_biUnion_of_mem P.part (mem_univ Q))
  have hreg : ∀ e, C.region e ⊆ (replaced D exc \ U)ᶜ := fun e =>
    (union_subset_union_left (C.zone_subset e)).trans (corridor_subset_open C e)
  have hg₂ : SupportedOn (both (rows U) (cols U) (replaced D exc \ U)ᶜ)
      (gprod (P.exc₂ᶜ.toList.map b₂) * gprod (P.exc₂ᶜ.toList.map w₂)) := by
    refine (supportedOn_gprod fun g hg => ?_).mul (supportedOn_gprod fun g hg => ?_)
    · obtain ⟨e, -, rfl⟩ := List.mem_map.mp hg
      rw [hb₂ e]; exact both_mono (hreg e)
    · obtain ⟨e, -, rfl⟩ := List.mem_map.mp hg
      rw [hw₂ e]; exact both_mono (hreg e)
  have hsrc : SupportedOn P.freeᶜ P.source := by
    obtain ⟨f, hf, hfeq⟩ := P.parts_source
    rw [hfeq]
    exact supportedOn_cprod fun Q _ =>
      (hf Q).mono (P.biUnion_part ▸ subset_biUnion_of_mem P.part (mem_univ Q))
  rw [P.vector_eq, P.gprod_layers, P.open_eq, pair_union rows_ne_cols P.disjoint_corridors_free]
  rw [map_mul (extendOp phys) (cprod excᶜ fun v => (P.diskGate v).op),
    map_mul (extendOp (rows U)) _ P.source,
    map_mul (extendOp (rows U)) (cprod excᶜ D.u), map_mul (extendOp (rows U)) (cprod P.exc₂ᶜ _)]
  refine layers_order e₁ e₂ e₀ ?_ ?_ ?_ (blank_mulVec _) (blank_mulVec _) (blank_mulVec _)
  · exact (supportedOn_extend_both hsrc).mul_comm supportedOn_pair
      (disjoint_both rows_ne_cols P.disjoint_corridors_free.symm)
  · exact (Insertion.supportedOn_blank _ 0).mul_comm hg₀
      (disjoint_both rows_ne_cols P.disjoint_corridors_free)
  · refine (Insertion.supportedOn_blank _ 0).mul_comm (.mul (Z := both (rows U) (cols U)
      (replaced D exc \ U)ᶜ) (supportedOn_extend_both ?_) (.mul (supportedOn_extend_both ?_) (.mul hg₂
        (hg₀.mono (both_mono P.free_compl_subset))))) (hopen Subset.rfl)
    · exact supportedOn_cprod fun v _ => (D.supp_u v).mono (zone_subset_open v)
    · exact supportedOn_cprod fun e _ => (P.corridorGate e).supp_op.mono
        (subset_union_left.trans (corridor_subset_open C e))

/-- **The branch vector is prepared by the chosen gates**, up to a number. -/
theorem exists_vector_eq_layers : ∃ c : ℂ, c ≠ 0 ∧ P.vector = c • (gprod (P.layers
    (fun v => (diskInsertion D v).1) (fun v => (diskInsertion D v).2) (fun e => (corridorInsertion C e).1)
      (fun e => (corridorInsertion C e).2) P.partGate).flatten *ᵥ Pi.single 0 1) := by
  obtain ⟨τ₁, h₁, e₁⟩ := insertion_row (P := D.toCutPass) phys_ne_copy excᶜ (isInsertion_disk (D := D))
  obtain ⟨τ₂, h₂, e₂⟩ := insertion_row (P := C.toCutPass) rows_ne_cols P.exc₂ᶜ (isInsertion_corridor (C := C))
  -- the factors of the source
  obtain ⟨f, hf, hfeq⟩ := P.parts_source
  have hfu : ∀ Q, IsUnit (f Q) := isUnit_factor (hfeq ▸ P.isUnit_source)
  have hfac : ∀ Q, IsFactor P.source (P.part Q) (f Q) := fun Q => by
    rw [hfeq]; exact isFactor_cprod P.disjoint_part hf hfu Q
  have hF : ∀ Q, IsFactor P.source (P.part Q) (factorOn P.source (P.part Q)) := fun Q =>
    isFactor_factorOn (hfac Q)
  choose z hz hzf using fun Q => (hfac Q).eq_smul (hF Q)
  have hs : P.source = (∏ Q, z Q) • cprod univ fun Q => factorOn P.source (P.part Q) := by
    conv_lhs => rw [hfeq, cprod_congr fun Q _ => hzf Q]
    exact cprod_smul z (commute_of_supp P.disjoint_part (fun Q => (hF Q).1) fun Q => (hF Q).1)
  obtain ⟨τ₀, h₀, e₀⟩ := source_row (ι := rows (opened D exc)) (κ := cols (opened D exc)) rows_ne_cols
    P.disjoint_part (fun Q => (hF Q).1) fun Q => P.isSourceGate_part ⟨_, hfac Q⟩
  have hne : ∀ {t : ℝ}, 0 < t → (t : ℂ) ≠ 0 := fun h => by exact_mod_cast h.ne'
  refine ⟨τ₁ * τ₂ * ((∏ Q, z Q) * τ₀), mul_ne_zero (mul_ne_zero (hne h₁) (hne h₂))
    (mul_ne_zero (prod_ne_zero_iff.mpr fun Q _ => hz Q) (hne h₀)),
    P.vector_eq_of_rows (fun e => (isInsertion_corridor e).1) (fun e => (isInsertion_corridor e).2.1)
      (fun Q => (P.isSourceGate_part ⟨_, hfac Q⟩).1) e₁ e₂ ?_⟩
  rw [P.biUnion_part] at e₀
  conv_lhs => rw [hs]
  rw [map_smul, Matrix.smul_mul, e₀, smul_smul]

end Pattern
end Pattern

/-! ### The gates at the places of the mesh -/

/-- The layers of a branch vector: the transported changes at the disks sorted by colors, the insertions of
the disks and the rotations, then the changes and the insertions at the corridors, and the sources. -/
inductive BranchLayer (c₁ c₂ : ℕ)
  | change₁ (k : Fin c₁) | small₁ | unitary₁ | rotation
  | change₂ (k : Fin c₂) | small₂ | unitary₂ | source

/-- All layers in the order of the operator product. -/
def BranchLayer.all (c₁ c₂ : ℕ) : List (BranchLayer c₁ c₂) :=
  (List.finRange c₁).map .change₁ ++ ([.small₁, .unitary₁, .rotation] ++
    ((List.finRange c₂).map .change₂ ++ [.small₂, .unitary₂, .source]))

theorem BranchLayer.length_all (c₁ c₂ : ℕ) : (BranchLayer.all c₁ c₂).length = c₁ + c₂ + 6 := by
  simp only [all, List.length_append, List.length_map, List.length_finRange, List.length_cons,
    List.length_nil]
  omega

section Pattern
variable {L : ℕ} [NeZero L] {q : ℕ} [NeZero q] {n : ℕ} [NeZero n] {sq : Site L → Vtx n} {δ₁ Λ₁ δ₂ Λ₂ η : ℝ}
  {c₁ c₂ ρ : ℕ} {D : DiskPass q sq δ₁ Λ₁ c₁ η ρ} {exc : Finset (Vtx n)} {ξ : ∀ v, D.Ξ v}
  {C : CorridorPass D δ₂ Λ₂ c₂ exc ξ} {ζ₁ ζ₂ : ℝ}

namespace Pattern
variable (P : Pattern C ζ₁ ζ₂)

/-- The gate at a junction. -/
def diskSlot (v : Vtx n) : BranchLayer c₁ c₂ → Gate (Spins L) q
  | .change₁ k => if v ∈ excᶜ ∧ D.color v = k then extendGate phys (tight (P.diskGate v)) else .idle ∅
  | .small₁ => if v ∈ excᶜ then (diskInsertion D v).1 else .idle ∅
  | .unitary₁ => if v ∈ excᶜ then (diskInsertion D v).2 else .idle ∅
  | .rotation => if v ∈ excᶜ then rowGate (opened D exc) (rotation D v) else .idle ∅
  | .source => P.partGate v
  | _ => .idle ∅

/-- The gate at a tested edge. -/
def corridorSlot (e : Tested exc) : BranchLayer c₁ c₂ → Gate (Spins L) q
  | .change₂ k => if e ∈ P.exc₂ᶜ ∧ C.color e = k then rowGate (opened D exc) (P.corridorGate e) else .idle ∅
  | .small₂ => if e ∈ P.exc₂ᶜ then (corridorInsertion C e).1 else .idle ∅
  | .unitary₂ => if e ∈ P.exc₂ᶜ then (corridorInsertion C e).2 else .idle ∅
  | _ => .idle ∅

/-- **The gate of the layer `l` at the place `p`**, a junction or an edge of the mesh. If the pattern has no
gate there, it is the identity with the empty support. -/
def slot (l : BranchLayer c₁ c₂) : Vtx n ⊕ Edg n → Gate (Spins L) q
  | .inl v => P.diskSlot v l
  | .inr e => if h : e.1 ∉ exc ∧ tip e ∉ exc then P.corridorSlot ⟨e, h⟩ l else .idle ∅

/-- The gates of one layer. The order of the places does not depend on the pattern. -/
def slotLayer (l : BranchLayer c₁ c₂) : List (Gate (Spins L) q) :=
  (univ : Finset (Vtx n ⊕ Edg n)).toList.map (P.slot l)

theorem exists_isFactor (Q : Vtx n) : ∃ f, IsFactor P.source (P.part Q) f := by
  obtain ⟨f, hf, hfeq⟩ := P.parts_source
  refine ⟨f Q, ?_⟩
  rw [hfeq]
  exact isFactor_cprod P.disjoint_part hf (isUnit_factor (hfeq ▸ P.isUnit_source)) Q

/-! #### The supports in one layer are disjoint -/

theorem disjoint_diskSlot {v v' : Vtx n} (h : v ≠ v') (l : BranchLayer c₁ c₂) :
    Disjoint (P.diskSlot v l).supp (P.diskSlot v' l).supp := by
  have hreg : Disjoint (both phys copy (D.region v)) (both phys copy (D.region v')) :=
    disjoint_both_family phys_ne_copy (CutPass.disjoint_region (P := D.toCutPass)) v v' h
  have h₁ := isInsertion_disk (D := D) v
  have h₂ := isInsertion_disk (D := D) v'
  cases l <;> simp only [diskSlot]
  case change₁ k =>
    split_ifs with a a'
    · refine (disjoint_map phys).mpr ((D.cone_disjoint v v' h (a.2.trans a'.2.symm)).mono ?_ ?_) <;>
        exact tight_supp_subset _
    all_goals simp [Gate.idle]
  case small₁ =>
    split_ifs
    · rw [h₁.1, h₂.1]; exact hreg
    all_goals simp [Gate.idle]
  case unitary₁ =>
    split_ifs
    · rw [h₁.2.1, h₂.2.1]; exact hreg
    all_goals simp [Gate.idle]
  case rotation =>
    split_ifs
    · exact ((disjoint_map _).mpr (CutPass.disjoint_zone (P := D.toCutPass) v v' h)).mono
        (rowGate_supp_subset _ _) (rowGate_supp_subset _ _)
    all_goals simp [Gate.idle]
  case source =>
    rw [(P.isSourceGate_part (P.exists_isFactor v)).1, (P.isSourceGate_part (P.exists_isFactor v')).1]
    exact disjoint_both rows_ne_cols (P.disjoint_part v v' h)
  all_goals simp [Gate.idle]

theorem disjoint_corridorSlot {e e' : Tested exc} (h : e ≠ e') (l : BranchLayer c₁ c₂) :
    Disjoint (P.corridorSlot e l).supp (P.corridorSlot e' l).supp := by
  have hreg : Disjoint (both (rows (opened D exc)) (cols (opened D exc)) (C.region e))
      (both (rows (opened D exc)) (cols (opened D exc)) (C.region e')) :=
    disjoint_both_family rows_ne_cols (CutPass.disjoint_region (P := C.toCutPass)) e e' h
  have h₁ := isInsertion_corridor (C := C) e
  have h₂ := isInsertion_corridor (C := C) e'
  cases l <;> simp only [corridorSlot]
  case change₂ k =>
    split_ifs with a a'
    · exact ((disjoint_map _).mpr (C.cone_disjoint e e' h (a.2.trans a'.2.symm))).mono
        (rowGate_supp_subset _ _) (rowGate_supp_subset _ _)
    all_goals simp [Gate.idle]
  case small₂ =>
    split_ifs
    · rw [h₁.1, h₂.1]; exact hreg
    all_goals simp [Gate.idle]
  case unitary₂ =>
    split_ifs
    · rw [h₁.2.1, h₂.2.1]; exact hreg
    all_goals simp [Gate.idle]
  all_goals simp [Gate.idle]

/-- A layer has gates only at the junctions or only at the edges. -/
theorem slot_idle (l : BranchLayer c₁ c₂) :
    (∀ v, P.diskSlot v l = .idle ∅) ∨ ∀ e, P.corridorSlot e l = .idle ∅ := by
  cases l
  case change₂ k => exact .inl fun _ => rfl
  case small₂ => exact .inl fun _ => rfl
  case unitary₂ => exact .inl fun _ => rfl
  all_goals exact .inr fun _ => rfl

theorem disjoint_slot (l : BranchLayer c₁ c₂) {p p' : Vtx n ⊕ Edg n} (h : p ≠ p') :
    Disjoint (P.slot l p).supp (P.slot l p').supp := by
  have hne : ∀ g g' : Gate (Spins L) q, g = .idle ∅ ∨ g' = .idle ∅ → Disjoint g.supp g'.supp := by
    intro g g' hg
    rcases hg with rfl | rfl
    · exact disjoint_empty_left _
    · exact disjoint_empty_right _
  rcases p with v | e <;> rcases p' with v' | e' <;> simp only [slot]
  · exact P.disjoint_diskSlot (fun h' => h (congrArg _ h')) l
  · rcases P.slot_idle l with h₁ | h₁
    · exact hne _ _ (.inl (h₁ v))
    · refine hne _ _ (.inr ?_)
      split_ifs with h₂
      exacts [h₁ _, rfl]
  · rcases P.slot_idle l with h₁ | h₁
    · exact hne _ _ (.inr (h₁ v'))
    · refine hne _ _ (.inl ?_)
      split_ifs with h₂
      exacts [h₁ _, rfl]
  · split_ifs with h₁ h₂
    · exact P.disjoint_corridorSlot (fun h' => h (congrArg _ (congrArg Subtype.val h'))) l
    · exact hne _ _ (.inr rfl)
    · exact hne _ _ (.inl rfl)
    · exact hne _ _ (.inl rfl)

/-- The supports of the gates in one layer are disjoint. -/
theorem disjoint_slotLayer (l : BranchLayer c₁ c₂) : DisjointLayer (P.slotLayer l) :=
  List.pairwise_map.mpr ((nodup_toList _).pairwise_of_forall_ne fun _ _ _ _ h => P.disjoint_slot l h)

/-! #### The product of a layer -/

theorem commute_slot (l : BranchLayer c₁ c₂) (p p' : Vtx n ⊕ Edg n) (h : p ≠ p') :
    Commute (P.slot l p).op (P.slot l p').op :=
  (P.slot l p).supp_op.commute (P.slot l p').supp_op (P.disjoint_slot l h)

theorem gprod_slotLayer_disk (l : BranchLayer c₁ c₂) (h : ∀ e, P.corridorSlot e l = .idle ∅) :
    gprod (P.slotLayer l) = cprod univ fun v => (P.diskSlot v l).op := by
  rw [slotLayer, gprod_toList, cprod_univ_of_injective (e := Sum.inl) Sum.inl_injective (P.commute_slot l)]
  · rfl
  · rintro (v | e) hp
    · exact absurd rfl (hp v)
    · simp only [slot]
      split_ifs with h₁
      · rw [h]; rfl
      · rfl

theorem gprod_slotLayer_corridor (l : BranchLayer c₁ c₂) (h : ∀ v, P.diskSlot v l = .idle ∅) :
    gprod (P.slotLayer l) = cprod univ fun e => (P.corridorSlot e l).op := by
  rw [slotLayer, gprod_toList, cprod_univ_of_injective (e := fun e : Tested exc => .inr e.1)
    (fun e e' h => Subtype.ext (Sum.inr_injective h)) (P.commute_slot l)]
  · refine cprod_congr fun e _ => ?_
    simp only [slot]
    rw [dif_pos e.2]
  · rintro (v | e) hp
    · simp only [slot]
      rw [h]; rfl
    · simp only [slot]
      rw [dif_neg fun h₁ => hp ⟨e, h₁⟩ rfl]; rfl

theorem gprod_flatMap {κ V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} (l : List κ)
    (f : κ → List (Gate V q)) : gprod (l.flatMap f) = (l.map fun k => gprod (f k)).prod := by
  rw [List.flatMap, gprod_flatten, List.map_map]; rfl

theorem gprod_diskLayer {l : BranchLayer c₁ c₂} (h : ∀ e, P.corridorSlot e l = .idle ∅) {s : Finset (Vtx n)}
    {f : Vtx n → Op (Spins L) q} (hc : ∀ i j, i ≠ j → Commute (f i) (f j))
    (hf : ∀ v, (P.diskSlot v l).op = if v ∈ s then f v else 1) : gprod (P.slotLayer l) = cprod s f := by
  rw [P.gprod_slotLayer_disk l h, cprod_congr fun v _ => hf v, cprod_univ_ite hc]

theorem gprod_corridorLayer {l : BranchLayer c₁ c₂} (h : ∀ v, P.diskSlot v l = .idle ∅)
    {s : Finset (Tested exc)} {f : Tested exc → Op (Spins L) q} (hc : ∀ i j, i ≠ j → Commute (f i) (f j))
    (hf : ∀ e, (P.corridorSlot e l).op = if e ∈ s then f e else 1) : gprod (P.slotLayer l) = cprod s f := by
  rw [P.gprod_slotLayer_corridor l h, cprod_congr fun e _ => hf e, cprod_univ_ite hc]

/-- **The product of all layers** is the product of the layers in `BranchVector.lean`. -/
theorem gprod_slotLayers : gprod ((BranchLayer.all c₁ c₂).flatMap P.slotLayer) = gprod (P.layers
    (fun v => (diskInsertion D v).1) (fun v => (diskInsertion D v).2) (fun e => (corridorInsertion C e).1)
      (fun e => (corridorInsertion C e).2) P.partGate).flatten := by
  have hop : ∀ {c : Prop} [Decidable c] {g : Gate (Spins L) q},
      (if c then g else Gate.idle ∅).op = if c then g.op else 1 := fun {c} _ {g} => by split_ifs <;> rfl
  have hd := disjoint_both_family phys_ne_copy (CutPass.disjoint_region (P := D.toCutPass))
  have hd' := disjoint_both_family (ι := rows (opened D exc)) (κ := cols (opened D exc)) rows_ne_cols
    (CutPass.disjoint_region (P := C.toCutPass))
  have i₁ := isInsertion_disk (D := D)
  have i₂ := isInsertion_corridor (C := C)
  -- the changes at the disks
  have e₁ : ((List.finRange c₁).map fun k => gprod (P.slotLayer (.change₁ k))).prod =
      extendOp phys (cprod excᶜ fun v => (P.diskGate v).op) := by
    have hc : ∀ v v', v ≠ v' → Commute (extendOp phys (P.diskGate v).op : Op (Spins L) q)
        (extendOp phys (P.diskGate v').op) := fun v v' h =>
      (commute_push (P := D.toCutPass) P.supp_H v v' h).map (extendOp phys)
    rw [extendOp_cprod, cprod_colors D.color hc]
    congr 1
    refine List.map_congr_left fun k _ => P.gprod_diskLayer (fun _ => rfl) hc fun v => ?_
    simp only [diskSlot, mem_filter]
    exact hop
  -- the changes at the corridors
  have e₂ : ((List.finRange c₂).map fun k => gprod (P.slotLayer (.change₂ k))).prod =
      extendOp (rows (opened D exc)) (cprod P.exc₂ᶜ fun e => (P.corridorGate e).op) := by
    have hc : ∀ e e', e ≠ e' → Commute (extendOp (rows (opened D exc)) (P.corridorGate e).op : Op (Spins L) q)
        (extendOp (rows (opened D exc)) (P.corridorGate e').op) := fun e e' h =>
      (commute_push (P := C.toCutPass) P.supp_H₂ e e' h).map (extendOp (rows (opened D exc)))
    rw [extendOp_cprod, cprod_colors C.color hc]
    congr 1
    refine List.map_congr_left fun k _ => P.gprod_corridorLayer (fun _ => rfl) hc fun e => ?_
    simp only [corridorSlot, mem_filter]
    rw [hop, rowGate_op]
  have e₃ : gprod (P.slotLayer .small₁) = gprod (excᶜ.toList.map fun v => (diskInsertion D v).1) := by
    rw [gprod_toList]
    exact P.gprod_diskLayer (fun _ => rfl)
      (commute_of_supp hd (fun v => (i₁ v).1 ▸ Gate.supp_op _) fun v => (i₁ v).1 ▸ Gate.supp_op _)
      fun v => hop
  have e₄ : gprod (P.slotLayer .unitary₁) = gprod (excᶜ.toList.map fun v => (diskInsertion D v).2) := by
    rw [gprod_toList]
    exact P.gprod_diskLayer (fun _ => rfl)
      (commute_of_supp hd (fun v => (i₁ v).2.1 ▸ Gate.supp_op _) fun v => (i₁ v).2.1 ▸ Gate.supp_op _)
      fun v => hop
  have e₅ : gprod (P.slotLayer .rotation) = extendOp (rows (opened D exc)) (cprod excᶜ D.u) := by
    rw [extendOp_cprod]
    refine P.gprod_diskLayer (fun _ => rfl) (fun v v' h =>
      (CutPass.comm_u (P := D.toCutPass) v v' h).map (extendOp (rows (opened D exc)))) fun v => ?_
    simp only [diskSlot]
    rw [hop, rowGate_op]; rfl
  have e₆ : gprod (P.slotLayer .small₂) = gprod (P.exc₂ᶜ.toList.map fun e => (corridorInsertion C e).1) := by
    rw [gprod_toList]
    exact P.gprod_corridorLayer (fun _ => rfl)
      (commute_of_supp hd' (fun e => (i₂ e).1 ▸ Gate.supp_op _) fun e => (i₂ e).1 ▸ Gate.supp_op _)
      fun e => hop
  have e₇ : gprod (P.slotLayer .unitary₂) =
      gprod (P.exc₂ᶜ.toList.map fun e => (corridorInsertion C e).2) := by
    rw [gprod_toList]
    exact P.gprod_corridorLayer (fun _ => rfl)
      (commute_of_supp hd' (fun e => (i₂ e).2.1 ▸ Gate.supp_op _) fun e => (i₂ e).2.1 ▸ Gate.supp_op _)
      fun e => hop
  have e₈ : gprod (P.slotLayer .source) = gprod ((univ : Finset (Vtx n)).toList.map P.partGate) := by
    rw [gprod_toList]
    exact P.gprod_slotLayer_disk _ fun _ => rfl
  rw [P.gprod_layers, BranchLayer.all, gprod_flatMap]
  simp only [List.map_append, List.map_map, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, Function.comp_def, mul_one]
  rw [e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈]
  simp only [Matrix.mul_assoc]

/-- All layers of a pattern, in the order of the operator product. -/
def slotLayers : List (List (Gate (Spins L) q)) := (BranchLayer.all c₁ c₂).map P.slotLayer

theorem length_slotLayers : P.slotLayers.length = c₁ + c₂ + 6 := by
  rw [slotLayers, List.length_map, BranchLayer.length_all]

/-- **The branch vector is prepared by the gates at the places**, up to a number. -/
theorem exists_vector_eq_slots : ∃ c : ℂ, c ≠ 0 ∧ P.vector =
    c • (gprod ((BranchLayer.all c₁ c₂).flatMap P.slotLayer) *ᵥ Pi.single 0 1) := by
  rw [P.gprod_slotLayers]
  exact P.exists_vector_eq_layers

theorem exists_vector_eq_slotLayers : ∃ c : ℂ, c ≠ 0 ∧
    P.vector = c • (gprod P.slotLayers.flatten *ᵥ Pi.single 0 1) := P.exists_vector_eq_slots

end Pattern
end Pattern

/-! ### Two branches with the same data near a place -/

/-- **The regions and colors of the two passes.** They depend neither on the Hamiltonian nor on the outcome of
the first pass. The set `home Q` contains the sites of the exceptional group with the label `Q`. -/
structure PassRegions (L n c₁ c₂ : ℕ) where
  zone₁ : Vtx n → Finset (Site L)
  N₁ : Vtx n → Finset (Site L)
  used : Vtx n → Finset (Site L)
  color₁ : Vtx n → Fin c₁
  home : Vtx n → Finset (Site L)
  zone₂ : Edg n → Finset (Site L)
  N₂ : Edg n → Finset (Site L)
  color₂ : Edg n → Fin c₂

/-- The sites of a place of the mesh, a junction or an edge. -/
def PassRegions.sites {L n c₁ c₂ : ℕ} (Γ : PassRegions L n c₁ c₂) : Vtx n ⊕ Edg n → Finset (Site L)
  | .inl v => Γ.zone₁ v ∪ Γ.N₁ v ∪ Γ.home v
  | .inr e => Γ.zone₂ e ∪ Γ.N₂ e

section Pattern
variable {L : ℕ} [NeZero L] {q : ℕ} [NeZero q] {n : ℕ} [NeZero n] {sq : Site L → Vtx n} {δ₁ Λ₁ δ₂ Λ₂ η : ℝ}
  {c₁ c₂ ρ : ℕ} {D D' : DiskPass q sq δ₁ Λ₁ c₁ η ρ} {exc exc' : Finset (Vtx n)} {ξ : ∀ v, D.Ξ v}
  {ξ' : ∀ v, D'.Ξ v} {C : CorridorPass D δ₂ Λ₂ c₂ exc ξ} {C' : CorridorPass D' δ₂ Λ₂ c₂ exc' ξ'} {ζ₁ ζ₂ : ℝ}

/-- The passes and the pattern have the regions `Γ`. -/
structure Pattern.HasRegions (P : Pattern C ζ₁ ζ₂) (Γ : PassRegions L n c₁ c₂) : Prop where
  zone₁ : D.zone = Γ.zone₁
  N₁ : D.N = Γ.N₁
  used : D.used = Γ.used
  color₁ : D.color = Γ.color₁
  zone₂ : ∀ e, C.zone e = Γ.zone₂ e.1
  N₂ : ∀ e, C.N e = Γ.N₂ e.1
  color₂ : ∀ e, C.color e = Γ.color₂ e.1
  home : ∀ x, x ∈ Γ.home (P.lab (sq x))

/-- The two branches have the same data at the junction `v`. -/
structure Pattern.SameDisk (P : Pattern C ζ₁ ζ₂) (P' : Pattern C' ζ₁ ζ₂) (v : Vtx n) : Prop where
  exc : v ∈ exc ↔ v ∈ exc'
  u : D.u v = D'.u v
  g : D.g v = D'.g v
  T : D.T v = D'.T v
  K : D.K v = D'.K v
  Rin : D.Rin v = D'.Rin v
  M : D.M v (ξ v) = D'.M v (ξ' v)
  O : P.O v = P'.O v
  H : P.H v = P'.H v

/-- The two branches have the same data at the edge `e`. -/
structure Pattern.SameCorridor (P : Pattern C ζ₁ ζ₂) (P' : Pattern C' ζ₁ ζ₂) (e : Edg n) : Prop where
  tested : (e.1 ∉ exc ∧ tip e ∉ exc) ↔ (e.1 ∉ exc' ∧ tip e ∉ exc')
  exc₂ : ∀ h h', (⟨e, h⟩ : Tested exc) ∈ P.exc₂ ↔ (⟨e, h'⟩ : Tested exc') ∈ P'.exc₂
  u : ∀ h h', C.u ⟨e, h⟩ = C'.u ⟨e, h'⟩
  g : ∀ h h', C.g ⟨e, h⟩ = C'.g ⟨e, h'⟩
  T : ∀ h h', C.T ⟨e, h⟩ = C'.T ⟨e, h'⟩
  K : ∀ h h', C.K ⟨e, h⟩ = C'.K ⟨e, h'⟩
  Rin : ∀ h h', C.Rin ⟨e, h⟩ = C'.Rin ⟨e, h'⟩
  O₂ : ∀ h h', P.O₂ ⟨e, h⟩ = P'.O₂ ⟨e, h'⟩
  H₂ : ∀ h h', P.H₂ ⟨e, h⟩ = P'.H₂ ⟨e, h'⟩
  E₁ : ∀ h h', P.E₁ ⟨e, h⟩ = P'.E₁ ⟨e, h'⟩
  E₂ : ∀ h h', P.E₂ ⟨e, h⟩ = P'.E₂ ⟨e, h'⟩

/-- **The two branches have the same data near the place `p`**: at `p`, and at all junctions and edges whose
regions meet the set `R`. The labels agree in `R`, and the amplitudes act in the same way on all sets whose
`z`-neighborhood lies in `R`. -/
structure Pattern.SameNear (P : Pattern C ζ₁ ζ₂) (P' : Pattern C' ζ₁ ζ₂) (Γ : PassRegions L n c₁ c₂) (z : ℕ)
    (p : Vtx n ⊕ Edg n) (R : Finset (Site L)) : Prop where
  disk : ∀ v, p = .inl v ∨ ¬ Disjoint (Γ.zone₁ v ∪ Γ.N₁ v) R → P.SameDisk P' v
  corridor : ∀ e, p = .inr e ∨ ¬ Disjoint (Γ.zone₂ e ∪ Γ.N₂ e) R → P.SameCorridor P' e
  lab : ∀ x ∈ R, P.lab (sq x) = P'.lab (sq x)
  amp : ∀ W, thicken W z ⊆ R → SameOn D.A D'.A W (thicken W z)

namespace Pattern
variable {P : Pattern C ζ₁ ζ₂} {P' : Pattern C' ζ₁ ζ₂} {Γ : PassRegions L n c₁ c₂} {z : ℕ}
  {p : Vtx n ⊕ Edg n} {R : Finset (Site L)}

theorem HasRegions.region₁ (hΓ : P.HasRegions Γ) (v : Vtx n) : D.region v = Γ.zone₁ v ∪ Γ.N₁ v := by
  rw [CutPass.region, hΓ.zone₁, hΓ.N₁]

theorem HasRegions.region₂ (hΓ : P.HasRegions Γ) (e : Tested exc) : C.region e = Γ.zone₂ e.1 ∪ Γ.N₂ e.1 := by
  rw [CutPass.region, hΓ.zone₂, hΓ.N₂]

theorem isUnit_replacement (C : CorridorPass D δ₂ Λ₂ c₂ exc ξ) {v : Vtx n} (hv : v ∈ excᶜ) :
    IsUnit (D.M v (ξ v)) := by
  have h : IsUnit (D.opened exc ξ) := C.A_eq ▸ isUnit_amp (P := C.toCutPass)
  rw [DiskPass.opened, isUnit_iff_isUnit_det, det_mul, det_mul] at h
  exact isUnit_of_cprod ((isUnit_iff_isUnit_det _).mpr
    (isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left h))) hv

theorem isUnit_rotation {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] {δ Λ : ℝ} {c : ℕ}
    (P : CutPass V q I δ Λ c) (i : I) : IsUnit (P.u i) :=
  ⟨⟨P.u i, star (P.u i), Unitary.mul_star_self_of_mem (P.unitary_u i),
    Unitary.star_mul_self_of_mem (P.unitary_u i)⟩, rfl⟩

/-- **A row at the junctions** acts in the same way on a set in `R`. -/
theorem sameOn_diskRow (hΓ : P.HasRegions Γ) (hΓ' : P'.HasRegions Γ) (h : P.SameNear P' Γ z p R)
    {S S' : Finset (Site L)} (hS : S ⊆ R) (hSS : ∀ v, ¬ Disjoint (D.region v) S → D.region v ⊆ S')
    {s s' : Finset (Vtx n)} {f f' : Vtx n → Op (Site L) q} (hf : ∀ v, SupportedOn (D.region v) (f v))
    (hf' : ∀ v, SupportedOn (D'.region v) (f' v)) (hu : ∀ v ∈ s, IsUnit (f v)) (hu' : ∀ v ∈ s', IsUnit (f' v))
    (hs : ∀ v, P.SameDisk P' v → (v ∈ s ↔ v ∈ s') ∧ f v = f' v) : SameOn (cprod s f) (cprod s' f') S S' := by
  have e : ∀ v, D'.region v = D.region v := fun v => by rw [hΓ.region₁, hΓ'.region₁]
  refine sameOn_of_sets (CutPass.disjoint_region (P := D.toCutPass)) hf (fun v => e v ▸ hf' v) hu hu'
    fun v hv => ⟨hSS v hv, hs v (h.disk v (.inr fun hd => hv ?_))⟩
  rw [hΓ.region₁]
  exact hd.mono_right hS

/-- **A row at the tested edges** acts in the same way on a set in `R`. -/
theorem sameOn_corridorRow (hΓ : P.HasRegions Γ) (hΓ' : P'.HasRegions Γ) (h : P.SameNear P' Γ z p R)
    {S S' : Finset (Site L)} (hS : S ⊆ R) (hSS : ∀ e, ¬ Disjoint (C.region e) S → C.region e ⊆ S')
    {s : Finset (Tested exc)} {s' : Finset (Tested exc')} {f : Tested exc → Op (Site L) q}
    {f' : Tested exc' → Op (Site L) q} (hf : ∀ e, SupportedOn (C.region e) (f e))
    (hf' : ∀ e, SupportedOn (C'.region e) (f' e)) (hu : ∀ e ∈ s, IsUnit (f e)) (hu' : ∀ e ∈ s', IsUnit (f' e))
    (hs : ∀ e, P.SameCorridor P' e → ∀ a a', ((⟨e, a⟩ : Tested exc) ∈ s ↔ (⟨e, a'⟩ : Tested exc') ∈ s') ∧
      f ⟨e, a⟩ = f' ⟨e, a'⟩) : SameOn (cprod s f) (cprod s' f') S S' := by
  refine sameOn_of_subtypes (CutPass.disjoint_region (P := C.toCutPass))
    (CutPass.disjoint_region (P := C'.toCutPass)) hf hf' hu hu' fun e he => ?_
  have h₁ : ¬ Disjoint (Γ.zone₂ e ∪ Γ.N₂ e) S := by
    rcases he with ⟨a, ha⟩ | ⟨a, ha⟩
    · rwa [hΓ.region₂] at ha
    · rwa [hΓ'.region₂] at ha
  have h₂ := h.corridor e (.inr fun hd => h₁ (hd.mono_right hS))
  refine ⟨h₂.tested, fun a a' => ⟨by rw [hΓ.region₂, hΓ'.region₂], hSS _ ?_, hs e h₂ a a'⟩⟩
  rwa [hΓ.region₂]

end Pattern
end Pattern

section Pattern
variable {L : ℕ} [NeZero L] {q : ℕ} [NeZero q] {n : ℕ} [NeZero n] {sq : Site L → Vtx n} {δ₁ Λ₁ δ₂ Λ₂ η : ℝ}
  {c₁ c₂ ρ : ℕ} {D D' : DiskPass q sq δ₁ Λ₁ c₁ η ρ} {exc exc' : Finset (Vtx n)} {ξ : ∀ v, D.Ξ v}
  {ξ' : ∀ v, D'.Ξ v} {C : CorridorPass D δ₂ Λ₂ c₂ exc ξ} {C' : CorridorPass D' δ₂ Λ₂ c₂ exc' ξ'} {ζ₁ ζ₂ : ℝ}
  {P : Pattern C ζ₁ ζ₂} {P' : Pattern C' ζ₁ ζ₂} {Γ : PassRegions L n c₁ c₂} {z : ℕ}
  {p : Vtx n ⊕ Edg n} {R : Finset (Site L)}

namespace Pattern

/-- **The amplitude with opened disks acts locally.** It differs from the base amplitude by operators on the
regions of the disks. -/
theorem sameOn_corridorAmp (hΓ : P.HasRegions Γ) (hΓ' : P'.HasRegions Γ)
    (hr₁ : ∀ v, DiamLE (Γ.zone₁ v ∪ Γ.N₁ v) ρ) (h : P.SameNear P' Γ z p R) {W : Finset (Site L)}
    (hW : thicken W (2 * ρ + z) ⊆ R) : SameOn C.A C'.A W (thicken W (2 * ρ + z)) := by
  have hreg : ∀ v, DiamLE (D.region v) ρ := fun v => by rw [hΓ.region₁]; exact hr₁ v
  have hd := CutPass.disjoint_region (P := D.toCutPass)
  -- the sets that are reached
  set W₁ := withRegions D.region W with hW₁
  set W₂ := thicken W₁ z with hW₂
  set W₃ := withRegions D.region W₂ with hW₃
  have t₁ : W₁ ⊆ thicken W ρ := withRegions_subset hreg
  have t₂ : W₂ ⊆ thicken W (ρ + z) := (thicken_mono t₁ le_rfl).trans (thicken_thicken_subset _ _ _)
  have t₃ : W₃ ⊆ thicken W (2 * ρ + z) := (withRegions_subset hreg).trans ((thicken_mono t₂ le_rfl).trans
    ((thicken_thicken_subset _ _ _).trans (thicken_mono Subset.rfl (by omega))))
  have a₁ : W ⊆ W₁ := subset_withRegions
  have a₂ : W₁ ⊆ W₂ := subset_thicken _ _
  have a₃ : W₂ ⊆ W₃ := subset_withRegions
  have r₃ : W₃ ⊆ R := t₃.trans hW
  have r₂ : W₂ ⊆ R := a₃.trans r₃
  have r₁ : W₁ ⊆ R := a₂.trans r₂
  have k₁ : ∀ v, ¬ Disjoint (D.region v) W₁ → D.region v ⊆ W₁ := fun v => region_subset_of_meets hd
  have k₃ : ∀ v, ¬ Disjoint (D.region v) W₃ → D.region v ⊆ W₃ := fun v => region_subset_of_meets hd
  have hz : ∀ (E : DiskPass q sq δ₁ Λ₁ c₁ η ρ) (v), E.zone v ⊆ E.region v := fun E v =>
    CutPass.zone_subset_region (P := E.toCutPass) v
  have hN : ∀ (E : DiskPass q sq δ₁ Λ₁ c₁ η ρ) (v), E.N v ⊆ E.region v := fun E v =>
    CutPass.N_subset_region (P := E.toCutPass) v
  -- the factors, from the right to the left
  have m₁ : SameOn (cprod excᶜ D.g) (cprod exc'ᶜ D'.g) W W₁ :=
    sameOn_diskRow hΓ hΓ' h (a₁.trans r₁) (fun v => region_subset_withRegions)
      (fun v => (D.supp_g v).mono (hz D v)) (fun v => (D'.supp_g v).mono (hz D' v)) (fun v _ => D.isUnit_g v)
      (fun v _ => D'.isUnit_g v) fun v hv => ⟨by rw [mem_compl, mem_compl, hv.exc], hv.g⟩
  have m₂ : SameOn (cprod excᶜ fun v => D.M v (ξ v)) (cprod exc'ᶜ fun v => D'.M v (ξ' v)) W₁ W₁ :=
    sameOn_diskRow hΓ hΓ' h r₁ k₁ (fun v => (D.supp_M v _).mono ((D.used_subset v).trans (hN D v)))
      (fun v => (D'.supp_M v _).mono ((D'.used_subset v).trans (hN D' v)))
      (fun v hv => isUnit_replacement C hv) (fun v hv => isUnit_replacement C' hv)
      fun v hv => ⟨by rw [mem_compl, mem_compl, hv.exc], hv.M⟩
  have m₃ : SameOn (cprod excᶜ fun v => (D.Rin v)⁻¹) (cprod exc'ᶜ fun v => (D'.Rin v)⁻¹) W₁ W₁ :=
    sameOn_diskRow hΓ hΓ' h r₁ k₁ (fun v => (D.supp_Rin v).inv.mono (hN D v))
      (fun v => (D'.supp_Rin v).inv.mono (hN D' v)) (fun v _ => isUnit_inv (D.isUnit_Rin v))
      (fun v _ => isUnit_inv (D'.isUnit_Rin v))
      fun v hv => ⟨by rw [mem_compl, mem_compl, hv.exc], by rw [hv.Rin]⟩
  have m₄ : SameOn (cprod univ fun v => (D.g v)⁻¹) (cprod univ fun v => (D'.g v)⁻¹) W₁ W₁ :=
    sameOn_diskRow hΓ hΓ' h r₁ k₁ (fun v => (D.supp_g v).inv.mono (hz D v))
      (fun v => (D'.supp_g v).inv.mono (hz D' v)) (fun v _ => isUnit_inv (D.isUnit_g v))
      (fun v _ => isUnit_inv (D'.isUnit_g v)) fun v hv => ⟨by simp, by rw [hv.g]⟩
  have m₅ : SameOn D.A D'.A W₁ W₂ := h.amp W₁ r₂
  have m₆ : SameOn (cprod univ D.u) (cprod univ D'.u) W₂ W₃ :=
    sameOn_diskRow hΓ hΓ' h r₂ (fun v => region_subset_withRegions) (fun v => (D.supp_u v).mono (hz D v))
      (fun v => (D'.supp_u v).mono (hz D' v)) (fun v _ => isUnit_rotation D.toCutPass v)
      (fun v _ => isUnit_rotation D'.toCutPass v) fun v hv => ⟨by simp, hv.u⟩
  have m₇ : SameOn (cprod excᶜ D.u)ᴴ (cprod exc'ᶜ D'.u)ᴴ W₃ W₃ := by
    rw [conjTranspose_cprod (CutPass.comm_u (P := D.toCutPass)),
      conjTranspose_cprod (CutPass.comm_u (P := D'.toCutPass))]
    exact sameOn_diskRow hΓ hΓ' h r₃ k₃ (fun v => (D.supp_u v).conjTranspose.mono (hz D v))
      (fun v => (D'.supp_u v).conjTranspose.mono (hz D' v)) (fun v _ => (isUnit_rotation D.toCutPass v).star)
      (fun v _ => (isUnit_rotation D'.toCutPass v).star)
      fun v hv => ⟨by rw [mem_compl, mem_compl, hv.exc], by rw [hv.u]⟩
  have e : ∀ {E : DiskPass q sq δ₁ Λ₁ c₁ η ρ} {t : Finset (Vtx n)} {x : ∀ v, E.Ξ v}
      (K : CorridorPass E δ₂ Λ₂ c₂ t x), K.A = (cprod tᶜ E.u)ᴴ * (cprod univ E.u * (E.A *
        (cprod univ (fun v => (E.g v)⁻¹) * cprod tᶜ fun v => (E.Rin v)⁻¹))) *
          cprod tᶜ (fun v => E.M v (x v)) * cprod tᶜ E.g := fun {E t x} K => by
    rw [K.A_eq, DiskPass.opened, outside_eq_amp (P := E.toCutPass) t]
  rw [e C, e C']
  have s₁ := m₄.mul m₃ Subset.rfl Subset.rfl
  have s₂ := m₅.mul s₁ Subset.rfl a₂
  have s₃ := m₆.mul s₂ a₂ a₃
  have s₄ := m₇.mul s₃ (a₂.trans a₃) Subset.rfl
  have s₅ := s₄.mul m₂ Subset.rfl (a₂.trans a₃)
  exact (s₅.mul m₁ a₁ (a₂.trans a₃)).mono Subset.rfl t₃

/-- **The source acts locally.** -/
theorem sameOn_source (hΓ : P.HasRegions Γ) (hΓ' : P'.HasRegions Γ)
    (hr₁ : ∀ v, DiamLE (Γ.zone₁ v ∪ Γ.N₁ v) ρ) (hr₂ : ∀ e, DiamLE (Γ.zone₂ e ∪ Γ.N₂ e) ρ)
    (h : P.SameNear P' Γ z p R) {W : Finset (Site L)} (hW : thicken W (6 * ρ + z) ⊆ R) :
    SameOn P.source P'.source W (thicken W (6 * ρ + z)) := by
  have hreg : ∀ v, DiamLE (D.region v) ρ := fun v => by rw [hΓ.region₁]; exact hr₁ v
  have hreg₂ : ∀ e, DiamLE (C.region e) ρ := fun e => by rw [hΓ.region₂]; exact hr₂ e.1
  have hd := CutPass.disjoint_region (P := D.toCutPass)
  have hd₂ := CutPass.disjoint_region (P := C.toCutPass)
  -- the sets that are reached
  set W₁ := withRegions D.region W with hW₁
  set W₂ := withRegions C.region W₁ with hW₂
  set W₃ := thicken W₂ (2 * ρ + z) with hW₃
  set W₄ := withRegions C.region W₃ with hW₄
  set W₅ := withRegions D.region W₄ with hW₅
  have t₁ : W₁ ⊆ thicken W ρ := withRegions_subset hreg
  have t₂ : W₂ ⊆ thicken W (2 * ρ) := (withRegions_subset hreg₂).trans ((thicken_mono t₁ le_rfl).trans
    ((thicken_thicken_subset _ _ _).trans (thicken_mono Subset.rfl (by omega))))
  have t₃ : W₃ ⊆ thicken W (4 * ρ + z) := (thicken_mono t₂ le_rfl).trans
    ((thicken_thicken_subset _ _ _).trans (thicken_mono Subset.rfl (by omega)))
  have t₄ : W₄ ⊆ thicken W (5 * ρ + z) := (withRegions_subset hreg₂).trans ((thicken_mono t₃ le_rfl).trans
    ((thicken_thicken_subset _ _ _).trans (thicken_mono Subset.rfl (by omega))))
  have t₅ : W₅ ⊆ thicken W (6 * ρ + z) := (withRegions_subset hreg).trans ((thicken_mono t₄ le_rfl).trans
    ((thicken_thicken_subset _ _ _).trans (thicken_mono Subset.rfl (by omega))))
  have a₁ : W ⊆ W₁ := subset_withRegions
  have a₂ : W₁ ⊆ W₂ := subset_withRegions
  have a₃ : W₂ ⊆ W₃ := subset_thicken _ _
  have a₄ : W₃ ⊆ W₄ := subset_withRegions
  have a₅ : W₄ ⊆ W₅ := subset_withRegions
  have r₅ : W₅ ⊆ R := t₅.trans hW
  have r₄ : W₄ ⊆ R := a₅.trans r₅
  have r₃ : W₃ ⊆ R := a₄.trans r₄
  have r₂ : W₂ ⊆ R := a₃.trans r₃
  have r₁ : W₁ ⊆ R := a₂.trans r₂
  have k₂ : ∀ e, ¬ Disjoint (C.region e) W₂ → C.region e ⊆ W₂ := fun e => region_subset_of_meets hd₂
  have k₄ : ∀ e, ¬ Disjoint (C.region e) W₄ → C.region e ⊆ W₄ := fun e => region_subset_of_meets hd₂
  have k₅ : ∀ v, ¬ Disjoint (D.region v) W₅ → D.region v ⊆ W₅ := fun v => region_subset_of_meets hd
  have hz : ∀ (E : DiskPass q sq δ₁ Λ₁ c₁ η ρ) (v), E.zone v ⊆ E.region v := fun E v =>
    CutPass.zone_subset_region (P := E.toCutPass) v
  have hz₂ : ∀ e, C.zone e ⊆ C.region e := fun e => CutPass.zone_subset_region (P := C.toCutPass) e
  have hz₂' : ∀ e, C'.zone e ⊆ C'.region e := fun e => CutPass.zone_subset_region (P := C'.toCutPass) e
  have hN₂ : ∀ e, C.N e ⊆ C.region e := fun e => CutPass.N_subset_region (P := C.toCutPass) e
  have hN₂' : ∀ e, C'.N e ⊆ C'.region e := fun e => CutPass.N_subset_region (P := C'.toCutPass) e
  have hc : ∀ {e : Edg n}, P.SameCorridor P' e → ∀ a a',
      ((⟨e, a⟩ : Tested exc) ∈ P.exc₂ᶜ ↔ (⟨e, a'⟩ : Tested exc') ∈ P'.exc₂ᶜ) := fun {e} he a a' => by
    rw [mem_compl, mem_compl, he.exc₂ a a']
  -- the factors, from the right to the left
  have m₁ : SameOn (cprod exc P.O) (cprod exc' P'.O) W W₁ :=
    sameOn_diskRow hΓ hΓ' h (a₁.trans r₁) (fun v => region_subset_withRegions)
      (fun v => (P.supp_O v).mono (hz D v)) (fun v => (P'.supp_O v).mono (hz D' v)) (fun v _ => P.isUnit_O v)
      (fun v _ => P'.isUnit_O v) fun v hv => ⟨hv.exc, hv.O⟩
  have m₂ : SameOn (cprod P.exc₂ᶜ fun e => P.E₁ e * P.E₂ e) (cprod P'.exc₂ᶜ fun e => P'.E₁ e * P'.E₂ e)
      W₁ W₂ :=
    sameOn_corridorRow hΓ hΓ' h r₁ (fun e => region_subset_withRegions)
      (fun e => (P.supp_E e).mono (sdiff_subset.trans (hz₂ e)))
      (fun e => (P'.supp_E e).mono (sdiff_subset.trans (hz₂' e)))
      (fun e _ => (P.isUnit_E₁ e).mul (P.isUnit_E₂ e)) (fun e _ => (P'.isUnit_E₁ e).mul (P'.isUnit_E₂ e))
      fun e he a a' => ⟨hc he a a', by rw [he.E₁ a a', he.E₂ a a']⟩
  have m₃ : SameOn (cprod P.exc₂ P.O₂) (cprod P'.exc₂ P'.O₂) W₂ W₂ :=
    sameOn_corridorRow hΓ hΓ' h r₂ k₂ (fun e => (P.supp_O₂ e).mono (hz₂ e))
      (fun e => (P'.supp_O₂ e).mono (hz₂' e)) (fun e _ => P.isUnit_O₂ e) (fun e _ => P'.isUnit_O₂ e)
      fun e he a a' => ⟨he.exc₂ a a', he.O₂ a a'⟩
  have m₄ : SameOn (cprod P.exc₂ᶜ fun e => (C.Rin e)⁻¹) (cprod P'.exc₂ᶜ fun e => (C'.Rin e)⁻¹) W₂ W₂ :=
    sameOn_corridorRow hΓ hΓ' h r₂ k₂ (fun e => (C.supp_Rin e).inv.mono (hN₂ e))
      (fun e => (C'.supp_Rin e).inv.mono (hN₂' e)) (fun e _ => isUnit_inv (C.isUnit_Rin e))
      (fun e _ => isUnit_inv (C'.isUnit_Rin e)) fun e he a a' => ⟨hc he a a', by rw [he.Rin a a']⟩
  have m₅ : SameOn (cprod univ fun e => (C.g e)⁻¹) (cprod univ fun e => (C'.g e)⁻¹) W₂ W₂ :=
    sameOn_corridorRow hΓ hΓ' h r₂ k₂ (fun e => (C.supp_g e).inv.mono (hz₂ e))
      (fun e => (C'.supp_g e).inv.mono (hz₂' e)) (fun e _ => isUnit_inv (C.isUnit_g e))
      (fun e _ => isUnit_inv (C'.isUnit_g e)) fun e he a a' => ⟨by simp, by rw [he.g a a']⟩
  have m₆ : SameOn C.A C'.A W₂ W₃ := sameOn_corridorAmp hΓ hΓ' hr₁ h r₃
  have m₇ : SameOn (cprod univ C.u) (cprod univ C'.u) W₃ W₄ :=
    sameOn_corridorRow hΓ hΓ' h r₃ (fun e => region_subset_withRegions) (fun e => (C.supp_u e).mono (hz₂ e))
      (fun e => (C'.supp_u e).mono (hz₂' e)) (fun e _ => isUnit_rotation C.toCutPass e)
      (fun e _ => isUnit_rotation C'.toCutPass e) fun e he a a' => ⟨by simp, he.u a a'⟩
  have m₈ : SameOn (cprod P.exc₂ C.T) (cprod P'.exc₂ C'.T) W₄ W₄ :=
    sameOn_corridorRow hΓ hΓ' h r₄ k₄ (fun e => (C.supp_T e).mono (hz₂ e))
      (fun e => (C'.supp_T e).mono (hz₂' e)) (fun e _ => C.isUnit_T e) (fun e _ => C'.isUnit_T e)
      fun e he a a' => ⟨he.exc₂ a a', he.T a a'⟩
  have m₉ : SameOn (cprod P.exc₂ C.u)ᴴ (cprod P'.exc₂ C'.u)ᴴ W₄ W₄ := by
    rw [conjTranspose_cprod (CutPass.comm_u (P := C.toCutPass)),
      conjTranspose_cprod (CutPass.comm_u (P := C'.toCutPass))]
    exact sameOn_corridorRow hΓ hΓ' h r₄ k₄ (fun e => (C.supp_u e).conjTranspose.mono (hz₂ e))
      (fun e => (C'.supp_u e).conjTranspose.mono (hz₂' e)) (fun e _ => (isUnit_rotation C.toCutPass e).star)
      (fun e _ => (isUnit_rotation C'.toCutPass e).star) fun e he a a' => ⟨he.exc₂ a a', by rw [he.u a a']⟩
  have m₁₀ : SameOn (cprod exc D.T) (cprod exc' D'.T) W₄ W₅ :=
    sameOn_diskRow hΓ hΓ' h r₄ (fun v => region_subset_withRegions) (fun v => (D.supp_T v).mono (hz D v))
      (fun v => (D'.supp_T v).mono (hz D' v)) (fun v _ => D.isUnit_T v) (fun v _ => D'.isUnit_T v)
      fun v hv => ⟨hv.exc, hv.T⟩
  have m₁₁ : SameOn (cprod exc D.u)ᴴ (cprod exc' D'.u)ᴴ W₅ W₅ := by
    rw [conjTranspose_cprod (CutPass.comm_u (P := D.toCutPass)),
      conjTranspose_cprod (CutPass.comm_u (P := D'.toCutPass))]
    exact sameOn_diskRow hΓ hΓ' h r₅ k₅ (fun v => (D.supp_u v).conjTranspose.mono (hz D v))
      (fun v => (D'.supp_u v).conjTranspose.mono (hz D' v)) (fun v _ => (isUnit_rotation D.toCutPass v).star)
      (fun v _ => (isUnit_rotation D'.toCutPass v).star) fun v hv => ⟨hv.exc, by rw [hv.u]⟩
  rw [source, source, CutPass.core, CutPass.core, outside_eq_amp (P := C.toCutPass),
    outside_eq_amp (P := C'.toCutPass), CutPass.outer, CutPass.outer, CutPass.outer, CutPass.outer]
  have s₁ := m₅.mul m₄ Subset.rfl Subset.rfl
  have s₂ := m₆.mul s₁ Subset.rfl a₃
  have s₃ := m₇.mul s₂ a₃ a₄
  have s₄ := (m₉.mul m₈ Subset.rfl Subset.rfl).mul s₃ (a₃.trans a₄) Subset.rfl
  have s₅ := s₄.mul (m₃.mul m₂ a₂ Subset.rfl) a₂ (a₃.trans a₄)
  have s₆ := (m₁₁.mul m₁₀ a₅ Subset.rfl).mul s₅ (a₂.trans (a₃.trans a₄)) a₅
  exact (s₆.mul m₁ a₁ (a₂.trans (a₃.trans (a₄.trans a₅)))).mono Subset.rfl t₅

end Pattern
end Pattern

section Pattern
variable {L : ℕ} [NeZero L] {q : ℕ} [NeZero q] {n : ℕ} [NeZero n] {sq : Site L → Vtx n} {δ₁ Λ₁ δ₂ Λ₂ η : ℝ}
  {c₁ c₂ ρ : ℕ} {D D' : DiskPass q sq δ₁ Λ₁ c₁ η ρ} {exc exc' : Finset (Vtx n)} {ξ : ∀ v, D.Ξ v}
  {ξ' : ∀ v, D'.Ξ v} {C : CorridorPass D δ₂ Λ₂ c₂ exc ξ} {C' : CorridorPass D' δ₂ Λ₂ c₂ exc' ξ'} {ζ₁ ζ₂ : ℝ}
  {P : Pattern C ζ₁ ζ₂} {P' : Pattern C' ζ₁ ζ₂} {Γ : PassRegions L n c₁ c₂} {z : ℕ}
  {p : Vtx n ⊕ Edg n} {R : Finset (Site L)}

namespace Pattern

/-! ### Supports and sizes of the gates -/

/-- A transported change acts near its cut. -/
theorem push_supp_subset {I : Type*} [Fintype I] [DecidableEq I] {δ Λ : ℝ} {c : ℕ}
    {Q : CutPass (Site L) q I δ Λ c} (i : I) {F : Gate (Site L) q} (hF : F.supp = Q.zone i)
    (hc : DiamLE (Q.cone i) ρ) : (tight (Q.push i F hF)).supp ⊆ thicken (Q.zone i) ρ := by
  have hop : (Q.push i F hF).op = Q.X * F.op * Q.X⁻¹ := rfl
  rcases (Q.zone i).eq_empty_or_nonempty with h | ⟨y, hy⟩
  · -- a change on a zone without sites is a number
    have h₁ : SupportedOn ∅ F.op := by have h₂ := F.supp_op; rwa [hF, h] at h₂
    have h₂ : (Q.push i F hF).op = F.op := by
      rw [hop, h₁.eq_smul_one, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, CutPass.X_mul_inv]
    rw [tight_supp_of_number (g := Q.push i F hF) (h₂ ▸ h₁)]
    exact empty_subset _
  · refine (tight_supp_subset _).trans fun x hx => mem_thicken.mpr ⟨y, hy, hc x hx y (Q.zone_subset i hy)⟩

/-- The gate at a place acts on the spins near this place. -/
theorem slot_supp (P : Pattern C ζ₁ ζ₂) (hΓ : P.HasRegions Γ) (l : BranchLayer c₁ c₂) (p : Vtx n ⊕ Edg n) :
    (P.slot l p).supp ⊆ spinsAt Spins.pos (thicken (Γ.sites p) ρ) := by
  have hempty : ∀ S : Finset (Spins L), (Gate.idle ∅ : Gate (Spins L) q).supp ⊆ S := fun S => empty_subset S
  have hboth : ∀ {ι κ : Site L ↪ Spins L}, (∀ x, Spins.pos (ι x) = x) → (∀ x, Spins.pos (κ x) = x) →
      ∀ {Z S : Finset (Site L)}, Z ⊆ S → both ι κ Z ⊆ spinsAt Spins.pos (thicken S ρ) :=
    by
      intro ι κ hι hκ Z S hZ y hy
      obtain ⟨x, hx, rfl | rfl⟩ := mem_both.mp hy
      · rw [mem_spinsAt, hι]; exact subset_thicken _ _ (hZ hx)
      · rw [mem_spinsAt, hκ]; exact subset_thicken _ _ (hZ hx)
  have hmap : ∀ {ι : Site L ↪ Spins L}, (∀ x, Spins.pos (ι x) = x) → ∀ {Z S : Finset (Site L)},
      Z ⊆ thicken S ρ → Z.map ι ⊆ spinsAt Spins.pos (thicken S ρ) := by
    intro ι hι Z S hZ y hy
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
    rw [mem_spinsAt, hι]; exact hZ hx
  rcases p with v | e
  · have s₁ : D.zone v ⊆ Γ.sites (.inl v) := by
      rw [hΓ.zone₁]; exact subset_union_left.trans subset_union_left
    have s₂ : D.region v ⊆ Γ.sites (.inl v) := by
      rw [hΓ.region₁]; exact subset_union_left
    have i₁ := isInsertion_disk (D := D) v
    cases l <;> simp only [slot, diskSlot]
    case change₁ k =>
      split_ifs
      · exact hmap (fun _ => rfl) ((push_supp_subset (Q := D.toCutPass) v (P.supp_H v) (D.diam_cone v)).trans
          (thicken_mono s₁ le_rfl))
      · exact hempty _
    case small₁ =>
      split_ifs
      · rw [i₁.1]; exact hboth (fun _ => rfl) (fun _ => rfl) s₂
      · exact hempty _
    case unitary₁ =>
      split_ifs
      · rw [i₁.2.1]; exact hboth (fun _ => rfl) (fun _ => rfl) s₂
      · exact hempty _
    case rotation =>
      split_ifs
      · exact (rowGate_supp_subset _ _).trans (hmap pos_rows (s₁.trans (subset_thicken _ _)))
      · exact hempty _
    case source =>
      rw [(P.isSourceGate_part (P.exists_isFactor v)).1]
      refine hboth pos_rows pos_cols fun x hx => mem_union_right _ ?_
      have h := hΓ.home x
      rwa [(P.mem_part.mp hx).1] at h
    all_goals exact hempty _
  · simp only [slot]
    split_ifs with he
    swap
    · exact hempty _
    have s₁ : C.zone ⟨e, he⟩ ⊆ Γ.sites (.inr e) := by
      rw [hΓ.zone₂]; exact subset_union_left
    have s₂ : C.region ⟨e, he⟩ ⊆ Γ.sites (.inr e) := by
      rw [hΓ.region₂]; exact Subset.rfl
    have i₁ := isInsertion_corridor (C := C) ⟨e, he⟩
    cases l <;> simp only [corridorSlot]
    case pos.change₂ k =>
      split_ifs
      · refine Subset.trans (fun y hy => ?_) (hmap (ι := rows (opened D exc)) pos_rows
          ((push_supp_subset (Q := C.toCutPass) ⟨e, he⟩ (P.supp_H₂ ⟨e, he⟩) (C.diam_cone ⟨e, he⟩)).trans
            (thicken_mono s₁ le_rfl)))
        obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
        rw [rows_inter hx]
        exact mem_map_of_mem _ hx
      · exact hempty _
    case pos.small₂ =>
      split_ifs
      · rw [i₁.1]; exact hboth pos_rows pos_cols s₂
      · exact hempty _
    case pos.unitary₂ =>
      split_ifs
      · rw [i₁.2.1]; exact hboth pos_rows pos_cols s₂
      · exact hempty _
    all_goals exact hempty _

/-- The support of a gate has diameter at most `ρ`. -/
theorem slot_diam (P : Pattern C ζ₁ ζ₂) (hr₁ : ∀ v, DiamLE (D.region v) ρ) (hr₂ : ∀ e, DiamLE (C.region e) ρ)
    (l : BranchLayer c₁ c₂) (p : Vtx n ⊕ Edg n) :
    ∀ a ∈ (P.slot l p).supp, ∀ b ∈ (P.slot l p).supp, Site.dist (Spins.pos a) (Spins.pos b) ≤ ρ := by
  have hidle : ∀ a ∈ (Gate.idle ∅ : Gate (Spins L) q).supp, ∀ b ∈ (Gate.idle ∅ : Gate (Spins L) q).supp,
      Site.dist (Spins.pos a) (Spins.pos b) ≤ ρ := fun a ha => absurd ha (notMem_empty a)
  have hsub : ∀ {S T : Finset (Spins L)}, S ⊆ T →
      (∀ a ∈ T, ∀ b ∈ T, Site.dist (Spins.pos a) (Spins.pos b) ≤ ρ) →
        ∀ a ∈ S, ∀ b ∈ S, Site.dist (Spins.pos a) (Spins.pos b) ≤ ρ :=
    fun h h' a ha b hb => h' a (h ha) b (h hb)
  rcases p with v | e
  · have i₁ := isInsertion_disk (D := D) v
    have d₁ := dist_both (ι := phys) (κ := copy) (fun _ => rfl) (fun _ => rfl) (hr₁ v)
    cases l <;> simp only [slot, diskSlot]
    case change₁ k =>
      split_ifs
      · exact dist_map (ι := phys) (fun _ => rfl) fun x hx y hy =>
          D.diam_cone v x (tight_supp_subset _ hx) y (tight_supp_subset _ hy)
      · exact hidle
    case small₁ =>
      split_ifs
      exacts [i₁.1 ▸ d₁, hidle]
    case unitary₁ =>
      split_ifs
      exacts [i₁.2.1 ▸ d₁, hidle]
    case rotation =>
      split_ifs
      · exact hsub (rowGate_supp_subset _ _) (dist_map pos_rows fun x hx y hy =>
          hr₁ v x (CutPass.zone_subset_region v hx) y (CutPass.zone_subset_region v hy))
      · exact hidle
    case source =>
      rw [(P.isSourceGate_part (P.exists_isFactor v)).1]
      exact dist_both pos_rows pos_cols fun x hx y hy =>
        P.lab_diam x y ((P.mem_part.mp hx).1.trans (P.mem_part.mp hy).1.symm)
    all_goals exact hidle
  · simp only [slot]
    split_ifs with he
    swap
    · exact hidle
    have i₁ := isInsertion_corridor (C := C) ⟨e, he⟩
    have d₁ := dist_both (ι := rows (opened D exc)) (κ := cols (opened D exc)) pos_rows pos_cols (hr₂ ⟨e, he⟩)
    cases l <;> simp only [corridorSlot]
    case pos.change₂ k =>
      split_ifs
      · exact hsub (rowGate_supp_subset _ _) (dist_map pos_rows (C.diam_cone ⟨e, he⟩))
      · exact hidle
    case pos.small₂ =>
      split_ifs
      exacts [i₁.1 ▸ d₁, hidle]
    case pos.unitary₂ =>
      split_ifs
      exacts [i₁.2.1 ▸ d₁, hidle]
    all_goals exact hidle

/-- Every gate is unitary or a small change. -/
theorem slot_unitary_or_small (P : Pattern C ζ₁ ζ₂) {η' : ℝ} (hη : 6 * η ≤ η') (hζ₁ : ζ₁ * Real.exp Λ₁ ≤ η')
    (hζ₂ : ζ₂ * Real.exp Λ₂ ≤ η') (l : BranchLayer c₁ c₂) (p : Vtx n ⊕ Edg n) :
    (P.slot l p).IsUnitary ∨ (P.slot l p).size ≤ η' := by
  have hidle : (Gate.idle ∅ : Gate (Spins L) q).IsUnitary := one_mem _
  have hrow : ∀ {U : Finset (Site L)} {g : Gate (Site L) q}, (rowGate U g).size = g.size := fun {U g} =>
    size_extendGate (tight g)
  rcases p with v | e
  · have i₁ := isInsertion_disk (D := D) v
    cases l <;> simp only [slot, diskSlot]
    case change₁ k =>
      split_ifs
      · refine .inr ?_
        rw [size_extendGate, size_tight]
        exact ((CutPass.size_push_le (P := D.toCutPass) v _ (P.supp_H v)).trans
          (mul_le_mul_of_nonneg_right (P.size_H v) (Real.exp_pos _).le)).trans hζ₁
      · exact .inl hidle
    case small₁ =>
      split_ifs
      exacts [.inr (i₁.2.2.2.1.trans hη), .inl hidle]
    case unitary₁ =>
      split_ifs
      exacts [.inl i₁.2.2.1, .inl hidle]
    case rotation =>
      split_ifs
      · exact .inl (isUnitary_extendGate (g := tight (rotation D v)) (D.unitary_u v))
      · exact .inl hidle
    case source => exact .inl (P.isSourceGate_part (P.exists_isFactor v)).2.1
    all_goals exact .inl hidle
  · simp only [slot]
    split_ifs with he
    swap
    · exact .inl hidle
    have i₁ := isInsertion_corridor (C := C) ⟨e, he⟩
    cases l <;> simp only [corridorSlot]
    case pos.change₂ k =>
      split_ifs
      · refine .inr ?_
        rw [hrow]
        exact ((CutPass.size_push_le (P := C.toCutPass) ⟨e, he⟩ _ (P.supp_H₂ ⟨e, he⟩)).trans
          (mul_le_mul_of_nonneg_right (P.size_H₂ ⟨e, he⟩) (Real.exp_pos _).le)).trans hζ₂
      · exact .inl hidle
    case pos.small₂ =>
      split_ifs
      exacts [.inr (i₁.2.2.2.1.trans hη), .inl hidle]
    case pos.unitary₂ =>
      split_ifs
      exacts [.inl i₁.2.2.1, .inl hidle]
    all_goals exact .inl hidle

/-! ### The gates are local functions of the data -/

/-- The opened sites agree in `R`. -/
theorem mem_opened_iff (hΓ : P.HasRegions Γ) (hΓ' : P'.HasRegions Γ) (h : P.SameNear P' Γ z p R) {x : Site L}
    (hx : x ∈ R) : x ∈ opened D exc ↔ x ∈ opened D' exc' := by
  simp only [opened, mem_biUnion, mem_compl]
  have hu : D'.used = D.used := by rw [hΓ.used, hΓ'.used]
  rw [hu]
  refine exists_congr fun v => and_congr_left fun hv => not_congr (h.disk v (.inr ?_)).exc
  have h₁ : x ∈ Γ.N₁ v := by rw [← hΓ.N₁]; exact D.used_subset v hv
  exact not_disjoint_iff.mpr ⟨x, mem_union_right _ h₁, hx⟩

theorem opened_inter_eq (hΓ : P.HasRegions Γ) (hΓ' : P'.HasRegions Γ) (h : P.SameNear P' Γ z p R)
    {S : Finset (Site L)} (hS : S ⊆ R) : opened D exc ∩ S = opened D' exc' ∩ S := by
  ext x
  rw [mem_inter, mem_inter]
  exact and_congr_left fun hx => mem_opened_iff hΓ hΓ' h (hS hx)

/-- The free sites agree in `R`. -/
theorem mem_free_iff (hΓ : P.HasRegions Γ) (hΓ' : P'.HasRegions Γ) (h : P.SameNear P' Γ z p R) {x : Site L}
    (hx : x ∈ R) : x ∈ P.free ↔ x ∈ P'.free := by
  have h₁ : x ∈ P.exc₂ᶜ.biUnion C.N ↔ x ∈ P'.exc₂ᶜ.biUnion C'.N := by
    simp only [mem_biUnion, mem_compl]
    have key : ∀ {e : Edg n}, x ∈ Γ.N₂ e → P.SameCorridor P' e := fun {e} he =>
      h.corridor e (.inr (not_disjoint_iff.mpr ⟨x, mem_union_right _ he, hx⟩))
    constructor
    · rintro ⟨⟨e, a⟩, he, hxe⟩
      rw [hΓ.N₂] at hxe
      have h₂ := key hxe
      exact ⟨⟨e, h₂.tested.mp a⟩, fun h₃ => he ((h₂.exc₂ a _).mpr h₃), by rw [hΓ'.N₂]; exact hxe⟩
    · rintro ⟨⟨e, a⟩, he, hxe⟩
      rw [hΓ'.N₂] at hxe
      have h₂ := key hxe
      exact ⟨⟨e, h₂.tested.mpr a⟩, fun h₃ => he ((h₂.exc₂ _ a).mp h₃), by rw [hΓ.N₂]; exact hxe⟩
  have h₂ : x ∈ D.unused exc ↔ x ∈ D'.unused exc' := by
    have hu : D'.used = D.used := by rw [hΓ.used, hΓ'.used]
    have hN : D'.N = D.N := by rw [hΓ.N₁, hΓ'.N₁]
    simp only [DiskPass.unused, mem_biUnion, mem_compl]
    rw [hu, hN]
    refine exists_congr fun v => and_congr_left fun hv => not_congr (h.disk v (.inr ?_)).exc
    have h₁ : x ∈ Γ.N₁ v := by rw [← hΓ.N₁]; exact (mem_sdiff.mp hv).1
    exact not_disjoint_iff.mpr ⟨x, mem_union_right _ h₁, hx⟩
  rw [free, free, mem_union, mem_union, h₁, h₂]

/-- The parts of the source agree. -/
theorem part_eq (hΓ : P.HasRegions Γ) (hΓ' : P'.HasRegions Γ) (h : P.SameNear P' Γ z p R) {Q : Vtx n}
    (hQ : Γ.home Q ⊆ R) : P.part Q = P'.part Q := by
  ext x
  rw [P.mem_part, P'.mem_part]
  constructor
  · rintro ⟨h₁, h₂⟩
    have hx : x ∈ R := hQ (h₁ ▸ hΓ.home x)
    exact ⟨(h.lab x hx).symm.trans h₁, fun h₃ => h₂ ((mem_free_iff hΓ hΓ' h hx).mpr h₃)⟩
  · rintro ⟨h₁, h₂⟩
    have hx : x ∈ R := hQ (h₁ ▸ hΓ'.home x)
    exact ⟨(h.lab x hx).trans h₁, fun h₃ => h₂ ((mem_free_iff hΓ hΓ' h hx).mp h₃)⟩

/-- **The gates are local functions of the data.** The Hamiltonians, the exceptional sets and the replacements
of the two branches can be different. If the data agree near a place, then the gates at this place are equal.
-/
theorem slot_congr (hΓ : P.HasRegions Γ) (hΓ' : P'.HasRegions Γ) (hr₁ : ∀ v, DiamLE (Γ.zone₁ v ∪ Γ.N₁ v) ρ)
    (hr₂ : ∀ e, DiamLE (Γ.zone₂ e ∪ Γ.N₂ e) ρ) (h : P.SameNear P' Γ z p R)
    (hR : thicken (Γ.sites p) (6 * ρ + z) ⊆ R) (l : BranchLayer c₁ c₂) : P.slot l p = P'.slot l p := by
  rcases p with v | e
  · have hv := h.disk v (.inl rfl)
    have hc : v ∈ excᶜ ↔ v ∈ exc'ᶜ := by rw [mem_compl, mem_compl, hv.exc]
    have s₀ : Γ.sites (.inl v) ⊆ R := (subset_thicken _ _).trans hR
    have s₁ : D.zone v ⊆ Γ.sites (.inl v) := by
      rw [hΓ.zone₁]; exact subset_union_left.trans subset_union_left
    have e₁ : D.zone v = D'.zone v := by rw [hΓ.zone₁, hΓ'.zone₁]
    have e₂ : D.N v = D'.N v := by rw [hΓ.N₁, hΓ'.N₁]
    have e₃ : diskInsertion D v = diskInsertion D' v := by
      rw [diskInsertion, diskInsertion, CutPass.region, CutPass.region, e₁, e₂, hv.u, hv.T, hv.Rin]
    cases l <;> simp only [slot, diskSlot]
    case change₁ k =>
      have h₁ : (P.diskGate v).op = (P'.diskGate v).op := by
        have hF : SupportedOn (D.zone v) (P.H v).op := P.supp_H v ▸ (P.H v).supp_op
        have hF' : SupportedOn (D'.zone v) (P.H v).op := e₁ ▸ hF
        have h₂ := (h.amp (D.zone v) ((thicken_mono s₁ (by omega)).trans hR)).conj (subset_thicken _ _)
          (((D.supp_K v).inv.mul hF).mul (D.supp_K v))
        change D.X * (P.H v).op * D.X⁻¹ = D'.X * (P'.H v).op * D'.X⁻¹
        rw [conj_X_eq (P := D.toCutPass) v hF, h₂.1, hv.K, ← hv.H, conj_X_eq (P := D'.toCutPass) v hF']
      rw [tight_congr h₁]
      exact if_congr (and_congr hc (by rw [hΓ.color₁, hΓ'.color₁])) rfl rfl
    case small₁ => rw [e₃]; exact if_congr hc rfl rfl
    case unitary₁ => rw [e₃]; exact if_congr hc rfl rfl
    case rotation =>
      have h₁ : rowGate (opened D exc) (rotation D v) = rowGate (opened D' exc') (rotation D' v) :=
        rowGate_congr hv.u (opened_inter_eq hΓ hΓ' h ((tight_supp_subset (rotation D v)).trans (s₁.trans s₀)))
      rw [h₁]; exact if_congr hc rfl rfl
    case source =>
      have h₁ : Γ.home v ⊆ Γ.sites (.inl v) := subset_union_right
      have h₂ := part_eq hΓ hΓ' h (h₁.trans s₀)
      have h₃ : P.part v ⊆ Γ.home v := fun x hx => by
        have h₄ := hΓ.home x
        rwa [(P.mem_part.mp hx).1] at h₄
      have h₄ : factorOn P.source (P.part v) = factorOn P'.source (P.part v) :=
        factorOn_congr (sameOn_source hΓ hΓ' hr₁ hr₂ h ((thicken_mono (h₃.trans h₁) le_rfl).trans hR))
      rw [partGate, partGate, ← h₂, h₄, opened_inter_eq hΓ hΓ' h (h₃.trans (h₁.trans s₀))]
  · have he := h.corridor e (.inl rfl)
    simp only [slot]
    by_cases a : e.1 ∉ exc ∧ tip e ∉ exc
    swap
    · rw [dif_neg a, dif_neg fun h' => a (he.tested.mpr h')]
    have a' := he.tested.mp a
    rw [dif_pos a, dif_pos a']
    have hc : (⟨e, a⟩ : Tested exc) ∈ P.exc₂ᶜ ↔ (⟨e, a'⟩ : Tested exc') ∈ P'.exc₂ᶜ := by
      rw [mem_compl, mem_compl, he.exc₂ a a']
    have s₀ : Γ.sites (.inr e) ⊆ R := (subset_thicken _ _).trans hR
    have s₁ : C.zone ⟨e, a⟩ ⊆ Γ.sites (.inr e) := by
      rw [hΓ.zone₂]; exact subset_union_left
    have e₁ : C.zone ⟨e, a⟩ = C'.zone ⟨e, a'⟩ := by rw [hΓ.zone₂, hΓ'.zone₂]
    have e₂ : C.N ⟨e, a⟩ = C'.N ⟨e, a'⟩ := by rw [hΓ.N₂, hΓ'.N₂]
    have e₄ : C.region ⟨e, a⟩ = C'.region ⟨e, a'⟩ := by rw [CutPass.region, CutPass.region, e₁, e₂]
    have e₃ : corridorInsertion C ⟨e, a⟩ = corridorInsertion C' ⟨e, a'⟩ := by
      have h₁ : C.region ⟨e, a⟩ ⊆ R := by rw [hΓ.region₂]; exact s₀
      rw [corridorInsertion, corridorInsertion, ← e₄, opened_inter_eq hΓ hΓ' h h₁, e₂, he.u a a', he.T a a',
        he.Rin a a']
    cases l <;> simp only [corridorSlot]
    case pos.change₂ k =>
      have hW : thicken (C.zone ⟨e, a⟩) (2 * ρ + z) ⊆ R := (thicken_mono s₁ (by omega)).trans hR
      have hF : SupportedOn (C.zone ⟨e, a⟩) (P.H₂ ⟨e, a⟩).op := P.supp_H₂ ⟨e, a⟩ ▸ (P.H₂ ⟨e, a⟩).supp_op
      have hF' : SupportedOn (C'.zone ⟨e, a'⟩) (P.H₂ ⟨e, a⟩).op := e₁ ▸ hF
      have h₂ := (sameOn_corridorAmp hΓ hΓ' hr₁ h hW).conj (subset_thicken _ _)
        (((C.supp_K ⟨e, a⟩).inv.mul hF).mul (C.supp_K ⟨e, a⟩))
      have h₃ : (P.corridorGate ⟨e, a⟩).op =
          C.A * ((C.K ⟨e, a⟩)⁻¹ * (P.H₂ ⟨e, a⟩).op * C.K ⟨e, a⟩) * C.A⁻¹ :=
        conj_X_eq (P := C.toCutPass) ⟨e, a⟩ hF
      have h₁ : (P.corridorGate ⟨e, a⟩).op = (P'.corridorGate ⟨e, a'⟩).op := by
        rw [h₃, h₂.1, he.K a a', ← conj_X_eq (P := C'.toCutPass) ⟨e, a'⟩ hF', he.H₂ a a']
        rfl
      have h₄ : rowGate (opened D exc) (P.corridorGate ⟨e, a⟩) =
          rowGate (opened D' exc') (P'.corridorGate ⟨e, a'⟩) :=
        rowGate_congr h₁ (opened_inter_eq hΓ hΓ' h ((minSupp_subset (h₃ ▸ h₂.2)).trans hW))
      rw [h₄]
      exact if_congr (and_congr hc (by rw [hΓ.color₂, hΓ'.color₂])) rfl rfl
    case pos.small₂ => rw [e₃]; exact if_congr hc rfl rfl
    case pos.unitary₂ => rw [e₃]; exact if_congr hc rfl rfl

end Pattern
end Pattern

/-! ### Families of branches -/

/-- A gate that is unitary or a change of size at most one has norm at most two, and so has its inverse. -/
theorem BranchLayers.norm_le_two {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {g : Gate V q}
    (h : g.IsUnitary ∨ g.size ≤ 1) : ‖g.op‖ ≤ 2 ∧ ‖g.inv‖ ≤ 2 := by
  have h₁ : ‖(1 : Op V q)‖ ≤ 1 := GateCalculus.norm_one_le
  rcases h with h | h
  · have h₂ : g.inv = star g.op := by
      calc g.inv = star g.op * g.op * g.inv := by rw [Unitary.star_mul_self_of_mem h, Matrix.one_mul]
        _ = star g.op := by rw [Matrix.mul_assoc, g.op_inv, Matrix.mul_one]
    have h₃ : ‖g.op‖ ≤ 1 := by
      have h₄ := CStarRing.norm_mul_mem_unitary (1 : Op V q) h
      rw [Matrix.one_mul] at h₄
      exact h₄.trans_le h₁
    rw [h₂, norm_star]
    exact ⟨h₃.trans one_le_two, h₃.trans one_le_two⟩
  · have key : ∀ A : Op V q, ‖A - 1‖ ≤ 1 → ‖A‖ ≤ 2 := fun A hA => by
      calc ‖A‖ = ‖(A - 1) + 1‖ := by rw [sub_add_cancel]
        _ ≤ ‖A - 1‖ + ‖(1 : Op V q)‖ := norm_add_le _ _
        _ ≤ 2 := by linarith
    rw [Gate.size] at h
    exact ⟨key _ (by linarith [norm_nonneg (g.inv - 1)]), key _ (by linarith [norm_nonneg (g.op - 1)])⟩

section Family
variable {L : ℕ} [NeZero L] {q : ℕ} [NeZero q] {n : ℕ} [NeZero n] {sq : Site L → Vtx n}
  {δ₁ Λ₁ δ₂ Λ₂ η ζ₁ ζ₂ : ℝ} {c₁ c₂ ρ z d : ℕ} {𝒳 : Bits L} {D : (𝒳.I → Bool) → DiskPass q sq δ₁ Λ₁ c₁ η ρ}
  {exc : (𝒳.I → Bool) → Finset (Vtx n)} {ξ : ∀ u v, (D u).Ξ v}
  {C : ∀ u, CorridorPass (D u) δ₂ Λ₂ c₂ (exc u) (ξ u)} (P : ∀ u, Pattern (C u) ζ₁ ζ₂)
  {Γ : PassRegions L n c₁ c₂}

/-- **A family of branches whose data are local functions of the bits.** For every input `u` there are two
passes and a pattern `P u`. If the bits at the sites `S p` determine the data near the place `p`, then every
gate at `p` is a family of gates on `S p` that is read from a table. -/
theorem exists_gateFams (hΓ : ∀ u, (P u).HasRegions Γ) (hr₁ : ∀ v, DiamLE (Γ.zone₁ v ∪ Γ.N₁ v) ρ)
    (hr₂ : ∀ e, DiamLE (Γ.zone₂ e ∪ Γ.N₂ e) ρ) (hη : 6 * η ≤ 1) (hζ₁ : ζ₁ * Real.exp Λ₁ ≤ 1)
    (hζ₂ : ζ₂ * Real.exp Λ₂ ≤ 1) {S : Vtx n ⊕ Edg n → Finset (Site L)} (hS : ∀ p, DiamLE (S p) d)
    (hΓS : ∀ p, thicken (Γ.sites p) (6 * ρ + z) ⊆ S p)
    (hloc : ∀ u u' p, (∀ i, 𝒳.posI i ∈ S p → u i = u' i) →
      (P u).SameNear (P u') Γ z p (thicken (Γ.sites p) (6 * ρ + z))) :
    ∃ fam : BranchLayer c₁ c₂ → Vtx n ⊕ Edg n → GateFam 𝒳 Spins.pos q d 2 0,
      (∀ l p x, (fam l p).gate x = (P x.1).slot l p) ∧ ∀ l p, (fam l p).sites = S p :=
  ⟨fun l p => GateFam.ofTable (fun u => (P u).slot l p) (S p) (hS p)
    (fun u => ((P u).slot_supp (hΓ u) l p).trans (spinsAt_mono ((thicken_mono Subset.rfl (by omega)).trans
      (hΓS p))))
    (fun u u' h => Pattern.slot_congr (hΓ u) (hΓ u') hr₁ hr₂ (hloc u u' p h) Subset.rfl l)
    (fun u => norm_le_two ((P u).slot_unitary_or_small hη hζ₁ hζ₂ l p)) le_rfl,
      fun _ _ _ => rfl, fun _ _ => rfl⟩

/-- The same as a `LayerFam`: the branch vectors are prepared by `c₁ + c₂ + 6` layers of gates that are read
from tables. -/
theorem exists_layerFam (hΓ : ∀ u, (P u).HasRegions Γ) (hr₁ : ∀ v, DiamLE (Γ.zone₁ v ∪ Γ.N₁ v) ρ)
    (hr₂ : ∀ e, DiamLE (Γ.zone₂ e ∪ Γ.N₂ e) ρ) (hη : 6 * η ≤ 1) (hζ₁ : ζ₁ * Real.exp Λ₁ ≤ 1)
    (hζ₂ : ζ₂ * Real.exp Λ₂ ≤ 1) {S : Vtx n ⊕ Edg n → Finset (Site L)} (hS : ∀ p, DiamLE (S p) d)
    (hΓS : ∀ p, thicken (Γ.sites p) (6 * ρ + z) ⊆ S p)
    (hloc : ∀ u u' p, (∀ i, 𝒳.posI i ∈ S p → u i = u' i) →
      (P u).SameNear (P u') Γ z p (thicken (Γ.sites p) (6 * ρ + z))) :
    ∃ F : LayerFam 𝒳 Spins.pos q d 2 0, F.layers.length = c₁ + c₂ + 6 ∧
      ∀ x : 𝒳.Cfg, ∃ c : ℂ, c ≠ 0 ∧ (P x.1).vector = c • F.vec x := by
  obtain ⟨fam, hfam, hsites⟩ := exists_gateFams P hΓ hr₁ hr₂ hη hζ₁ hζ₂ hS hΓS hloc
  have hgates : ∀ l (x : 𝒳.Cfg), gatesAt ((univ : Finset (Vtx n ⊕ Edg n)).toList.map (fam l)) x =
      (P x.1).slotLayer l := fun l x => by
    rw [gatesAt, List.map_map]
    exact List.map_congr_left fun p _ => hfam l p x
  let F : LayerFam 𝒳 Spins.pos q d 2 0 :=
    { layers := (BranchLayer.all c₁ c₂).map fun l => (d, (univ : Finset (Vtx n ⊕ Edg n)).toList.map (fam l))
      diam := fun p hp g hg => by
        obtain ⟨l, -, rfl⟩ := List.mem_map.mp hp
        obtain ⟨p, -, rfl⟩ := List.mem_map.mp hg
        rw [hsites]
        exact hS p
      disjoint := fun p hp x => by
        obtain ⟨l, -, rfl⟩ := List.mem_map.mp hp
        dsimp only
        rw [hgates]
        exact (P x.1).disjoint_slotLayer l }
  refine ⟨F, ?_, fun x => ?_⟩
  · change ((BranchLayer.all c₁ c₂).map _).length = _
    rw [List.length_map, BranchLayer.length_all]
  · obtain ⟨c, hc, h⟩ := (P x.1).exists_vector_eq_slots
    refine ⟨c, hc, ?_⟩
    have h₁ : gatesAt F.all x = (BranchLayer.all c₁ c₂).flatMap (P x.1).slotLayer := by
      rw [LayerFam.all, gatesAt, List.map_flatten, List.map_map, List.map_map, List.flatMap]
      congr 1
      exact List.map_congr_left fun l _ => hgates l x
    rw [h, LayerFam.vec, h₁]

end Family

end LocalExpectations
