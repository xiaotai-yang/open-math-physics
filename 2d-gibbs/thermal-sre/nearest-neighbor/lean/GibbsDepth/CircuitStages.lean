import GibbsDepth.ChangeOfScale
import GibbsDepth.ScaleCircuits

/-!
# The stages of the change of scale with circuits (part H3)

`stages` proves `StagesStatement q` of `ScaleCircuits.lean`. If all visits of the nine stages and of the
final stage are possible with weak changes that have the property `PB` and unitaries that have the property
`PW`, then the operator is a positive combination of at most `74` layers of such operations, applied to the
final inputs. This is `ChangeOfScale.branchSum_stages` with properties in place of the size bound, and without
the conversion stage. The tiles, the order of the visits and the rounds are those of `Visits.lean` and
`ChangeOfScale.lean`.

1. *Operations in a prescribed order.* `ResolvedBy` is `Resolved` of `Resolved.lean` with properties in place
   of the size bound, see `resolved_iff`. Rules: `mono`, `imp`, `append`, `step`, `sum` (positive
   combinations), `conj` (conjugation of all operations), `of_sublist` (additional patches).
   `ResolvedBy.exists_branches` writes a resolution as one sum over all branches.
2. *Layers.* `LayersBy PB PW 𝒜 k r A` is the conclusion of `StagesStatement`. Rules: `mono`, `trans`
   (composition), `of_sum` (positive combinations). `ResolvedBy.layers` gives two layers for every round of
   disjoint patches.
3. *Visits.* `resolvedBy_of_replacement` gives one visit from one replacement on the block of a tile.
   `resolvedBy_stage` and `resolvedBy_stages` are the inductions over the visits of one stage and over the
   stages.
4. *Separation.* `exists_separated_layers` moves the weak changes of one branch to the left of all unitaries
   and sorts them into a bounded number of disjoint layers. `LayersBy.separate` does this for all branches.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

/-! ### Operations with given properties in a prescribed order -/

section General
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {PB PB' PW PW' : Gate V q → Prop}
  {𝒜 ℬ : Op V q → Prop} {Ps Ps' : List (Finset V)} {A : Op V q}

/-- `Resolved` is the case of the size bound. -/
theorem resolved_iff {η : ℝ} :
    Resolved η 𝒜 Ps A ↔ ResolvedBy (fun g => g.size ≤ η) (fun _ => True) 𝒜 Ps A := by
  induction Ps generalizing A with
  | nil => exact Iff.rfl
  | cons P Ps ih => simp only [Resolved, ResolvedBy, ih, and_true]

/-- Weaker properties and a larger class of final operators. The new properties are needed only for gates
inside one of the patches. -/
theorem ResolvedBy.mono (h : ResolvedBy PB PW 𝒜 Ps A) (h𝒜 : ∀ A, 𝒜 A → ℬ A)
    (hB : ∀ P ∈ Ps, ∀ g : Gate V q, g.supp ⊆ P → PB g → PB' g)
    (hW : ∀ P ∈ Ps, ∀ g : Gate V q, g.supp ⊆ P → g.IsUnitary → PW g → PW' g) :
    ResolvedBy PB' PW' ℬ Ps A := by
  induction Ps generalizing A with
  | nil => exact h𝒜 A h
  | cons P Ps ih =>
    obtain ⟨E, _, p, B, W, A', hp, hBW, hA', hA⟩ := h
    rw [List.forall_mem_cons] at hB hW
    refine ⟨E, _, p, B, W, A', hp, fun e => ?_, fun e => ih (hA' e) hB.2 hW.2, hA⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hBW e
    exact ⟨h1, hB.1 _ h1 h2, h3, h4, hW.1 _ h3 h4 h5⟩

/-- A larger class of final operators. -/
theorem ResolvedBy.imp (h : ResolvedBy PB PW 𝒜 Ps A) (h𝒜 : ∀ A, 𝒜 A → ℬ A) : ResolvedBy PB PW ℬ Ps A :=
  h.mono h𝒜 (fun _ _ _ _ h => h) fun _ _ _ _ _ h => h

theorem ResolvedBy.append_iff :
    ResolvedBy PB PW 𝒜 (Ps ++ Ps') A ↔ ResolvedBy PB PW (ResolvedBy PB PW 𝒜 Ps') Ps A := by
  induction Ps generalizing A with
  | nil => exact Iff.rfl
  | cons P Ps ih => simp only [List.cons_append, ResolvedBy, ih]

/-- Composition of two resolutions. -/
theorem ResolvedBy.append (h : ResolvedBy PB PW ℬ Ps A) (hℬ : ∀ A, ℬ A → ResolvedBy PB PW 𝒜 Ps' A) :
    ResolvedBy PB PW 𝒜 (Ps ++ Ps') A := append_iff.mpr (h.imp hℬ)

/-- One more step in front. For `Ps = []` this is a resolution with one patch. -/
theorem ResolvedBy.step {P : Finset V} {E : Type} [Fintype E] {p : E → ℝ} {B W : E → Gate V q}
    {A' : E → Op V q} (hp : ∀ e, 0 ≤ p e)
    (hBW : ∀ e, (B e).supp ⊆ P ∧ PB (B e) ∧ (W e).supp ⊆ P ∧ (W e).IsUnitary ∧ PW (W e))
    (hA' : ∀ e, ResolvedBy PB PW 𝒜 Ps (A' e))
    (hA : A = ∑ e, (p e : ℂ) • ((B e).op * (W e).op * A' e * ((B e).op * (W e).op)ᴴ)) :
    ResolvedBy PB PW 𝒜 (P :: Ps) A := ⟨E, inferInstance, p, B, W, A', hp, hBW, hA', hA⟩

/-- Positive combinations of resolutions with at least one patch. -/
theorem ResolvedBy.sum {P : Finset V} {E : Type} [Fintype E] {p : E → ℝ} (hp : ∀ e, 0 ≤ p e)
    {A : E → Op V q} (h : ∀ e, ResolvedBy PB PW 𝒜 (P :: Ps) (A e)) :
    ResolvedBy PB PW 𝒜 (P :: Ps) (∑ e, (p e : ℂ) • A e) := by
  choose E' hE' p' B W A' hp' hBW hA' hA using h
  refine ResolvedBy.step (E := Σ e, E' e) (p := fun z => p z.1 * p' z.1 z.2) (B := fun z => B z.1 z.2)
    (W := fun z => W z.1 z.2) (A' := fun z => A' z.1 z.2) (fun z => mul_nonneg (hp _) (hp' _ _))
    (fun z => hBW _ _) (fun z => hA' _ _) ?_
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun e _ => ?_
  rw [hA e, smul_sum]
  exact sum_congr rfl fun e' _ => by rw [smul_smul, ← Complex.ofReal_mul]

/-- **Conjugation.** Conjugate the operator and all operations by `G`, where `G' G = 1`. The map `Φ` replaces
a gate `g` by `G g G'`, for example `Gate.push`, and `F` enlarges the patches. -/
theorem ResolvedBy.conj {G G' : Op V q} (hG : G' * G = 1) {Φ : Gate V q → Gate V q}
    {F : Finset V → Finset V} (hΦ : ∀ g, (Φ g).op = G * g.op * G')
    (hF : ∀ P ∈ Ps, ∀ g : Gate V q, g.supp ⊆ P → (Φ g).supp ⊆ F P) (hB : ∀ g, PB g → PB' (Φ g))
    (hW : ∀ g : Gate V q, g.IsUnitary → PW g → (Φ g).IsUnitary ∧ PW' (Φ g))
    (h𝒜 : ∀ A, 𝒜 A → ℬ (G * A * Gᴴ)) (h : ResolvedBy PB PW 𝒜 Ps A) :
    ResolvedBy PB' PW' ℬ (Ps.map F) (G * A * Gᴴ) := by
  induction Ps generalizing A with
  | nil => exact h𝒜 A h
  | cons P Ps ih =>
    obtain ⟨E, _, p, B, W, A', hp, hBW, hA', hA⟩ := h
    rw [List.forall_mem_cons] at hF
    refine ResolvedBy.step hp (B := fun e => Φ (B e)) (W := fun e => Φ (W e))
      (A' := fun e => G * A' e * Gᴴ) (fun e => ?_) (fun e => ih hF.2 (hA' e)) ?_
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hBW e
      exact ⟨hF.1 _ h1, hB _ h2, hF.1 _ h3, hW _ h4 h5⟩
    · rw [hA, Matrix.mul_sum, Matrix.sum_mul]
      refine sum_congr rfl fun e _ => ?_
      have e1 : (Φ (B e)).op * (Φ (W e)).op * G = G * ((B e).op * (W e).op) := by
        rw [hΦ, hΦ]
        calc G * (B e).op * G' * (G * (W e).op * G') * G =
            G * (B e).op * (G' * G) * (W e).op * (G' * G) := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [hG]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      rw [Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      calc G * ((B e).op * (W e).op * A' e * ((B e).op * (W e).op)ᴴ) * Gᴴ =
          G * ((B e).op * (W e).op) * A' e * (G * ((B e).op * (W e).op))ᴴ := by
            rw [conjTranspose_mul G]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [← e1, conjTranspose_mul _ G]; simp only [Matrix.mul_assoc]

/-- Additional patches without an operation. -/
theorem ResolvedBy.of_sublist (hB : PB (Gate.idle ∅)) (hW : PW (Gate.idle ∅)) (hs : Ps.Sublist Ps')
    (h : ResolvedBy PB PW 𝒜 Ps A) : ResolvedBy PB PW 𝒜 Ps' A := by
  induction hs generalizing A with
  | slnil => exact h
  | cons P _ ih =>
    exact ResolvedBy.step (E := Unit) (p := fun _ => 1) (B := fun _ => Gate.idle ∅)
      (W := fun _ => Gate.idle ∅) (A' := fun _ => A) (fun _ => zero_le_one)
      (fun _ => ⟨empty_subset _, hB, empty_subset _, Gate.isUnitary_idle _, hW⟩) (fun _ => ih h)
      (by simp [Gate.idle])
  | cons₂ P _ ih =>
    obtain ⟨E, _, p, B, W, A', hp, hBW, hA', hA⟩ := h
    exact ⟨E, _, p, B, W, A', hp, hBW, fun e => ih (hA' e), hA⟩

/-! ### All branches in one sum -/

namespace CircuitStages

/-- The operations of one branch: a list of patches, each with a weak change and a unitary. -/
abbrev Ops (V : Type*) [Fintype V] [DecidableEq V] (q : ℕ) := List (Finset V × Gate V q × Gate V q)

/-- The gates of a branch in their order. -/
def Ops.gates (x : Ops V q) : List (Gate V q) := x.flatMap fun t => [t.2.1, t.2.2]

/-- The weak changes have the property `PB` and the unitaries the property `PW`, inside their patches. -/
def Ops.OK (PB PW : Gate V q → Prop) (x : Ops V q) : Prop :=
  ∀ t ∈ x, t.2.1.supp ⊆ t.1 ∧ PB t.2.1 ∧ t.2.2.supp ⊆ t.1 ∧ t.2.2.IsUnitary ∧ PW t.2.2

theorem Ops.gprod_gates_cons (t : Finset V × Gate V q × Gate V q) (x : Ops V q) :
    gprod (Ops.gates (t :: x)) = t.2.1.op * t.2.2.op * gprod x.gates := by
  simp [Ops.gates, List.flatMap_cons, Matrix.mul_assoc]

/-- **One round.** If the patches are disjoint, the weak changes form one layer and the unitaries another. -/
theorem Ops.OK.round {x : Ops V q} (hx : x.OK PB PW) (hd : (x.map Prod.fst).Pairwise Disjoint) :
    DisjointLayer (x.map fun t => t.2.1) ∧ DisjointLayer (x.map fun t => t.2.2) ∧
      gprod x.gates = gprod (x.map fun t => t.2.1) * gprod (x.map fun t => t.2.2) := by
  rw [List.pairwise_map] at hd
  refine ⟨List.pairwise_map.mpr (hd.imp_of_mem fun hs ht h => disjoint_of_subset_left (hx _ hs).1
    (disjoint_of_subset_right (hx _ ht).1 h)), List.pairwise_map.mpr (hd.imp_of_mem fun hs ht h =>
      disjoint_of_subset_left (hx _ hs).2.2.1 (disjoint_of_subset_right (hx _ ht).2.2.1 h)), ?_⟩
  induction x with
  | nil => simp [Ops.gates]
  | cons t x ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hd
    obtain ⟨ht, hx'⟩ := List.forall_mem_cons.mp hx
    have hc : Commute t.2.2.op (gprod (x.map fun t => t.2.1)) :=
      commute_gprod_of_disjoint t.2.2.supp_op fun g hg => by
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hg
        exact (disjoint_of_subset_left ht.2.2.1 (disjoint_of_subset_right (hx' s hs).1 (h1 s hs))).symm
    rw [Ops.gprod_gates_cons, ih hx' h2, List.map_cons, gprod_cons, List.map_cons, gprod_cons]
    calc t.2.1.op * t.2.2.op * (gprod (x.map fun t => t.2.1) * gprod (x.map fun t => t.2.2)) =
        t.2.1.op * (t.2.2.op * gprod (x.map fun t => t.2.1)) * gprod (x.map fun t => t.2.2) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hc.eq]; simp only [Matrix.mul_assoc]

end CircuitStages

open CircuitStages

/-- **All branches in one sum.** Every branch has one weak change and one unitary for each patch of the list,
in the order of the list. -/
theorem ResolvedBy.exists_branches (h : ResolvedBy PB PW 𝒜 Ps A) :
    ∃ (E : Type) (_ : Fintype E) (p : E → ℝ) (x : E → Ops V q) (A' : E → Op V q),
      (∀ e, 0 ≤ p e) ∧ (∀ e, (x e).map Prod.fst = Ps ∧ (x e).OK PB PW) ∧ (∀ e, 𝒜 (A' e)) ∧
      A = ∑ e, (p e : ℂ) • (gprod (x e).gates * A' e * (gprod (x e).gates)ᴴ) := by
  induction Ps generalizing A with
  | nil => exact ⟨Unit, inferInstance, fun _ => 1, fun _ => [], fun _ => A, fun _ => zero_le_one,
      fun _ => ⟨rfl, fun _ ht => absurd ht List.not_mem_nil⟩, fun _ => h, by simp [Ops.gates]⟩
  | cons P Ps ih =>
    obtain ⟨E, _, p, B, W, A', hp, hBW, hA', hA⟩ := h
    choose E' hE' p' x' A'' hp' hx' hA'' hsum using fun e => ih (hA' e)
    refine ⟨Σ e, E' e, inferInstance, fun z => p z.1 * p' z.1 z.2,
      fun z => (P, B z.1, W z.1) :: x' z.1 z.2, fun z => A'' z.1 z.2,
      fun z => mul_nonneg (hp _) (hp' _ _), fun z => ⟨?_, ?_⟩, fun z => hA'' _ _, ?_⟩
    · rw [List.map_cons, (hx' z.1 z.2).1]
    · exact List.forall_mem_cons.mpr ⟨hBW z.1, (hx' z.1 z.2).2⟩
    · rw [hA, Fintype.sum_sigma]
      refine sum_congr rfl fun e _ => ?_
      rw [hsum e, Matrix.mul_sum, Matrix.sum_mul, smul_sum]
      refine sum_congr rfl fun e' _ => ?_
      rw [Ops.gprod_gates_cons, conjTranspose_mul (_ * _) (gprod _), Matrix.mul_smul, Matrix.smul_mul,
        smul_smul, Complex.ofReal_mul]
      simp only [Matrix.mul_assoc]

end General

/-! ### Layers -/

section Layers
open CircuitStages
variable {L q : ℕ} [NeZero L] {PB PB' PW PW' : Gate (Site L) q → Prop} {𝒜 ℬ : Op (Site L) q → Prop}
  {k k' r r' : ℕ} {A : Op (Site L) q}

/-- **Layers with given properties.** `A` is a positive combination of operators of the class `𝒜`, each of
them conjugated by at most `k` layers of gates of diameter at most `r`. A layer consists of weak changes with
the property `PB`, or of unitaries with the property `PW`. This is the conclusion of `StagesStatement`. -/
def LayersBy (PB PW : Gate (Site L) q → Prop) (𝒜 : Op (Site L) q → Prop) (k r : ℕ)
    (A : Op (Site L) q) : Prop :=
  ∃ (Z : Type) (_ : Fintype Z) (c : Z → ℝ) (ls : Z → List (List (Gate (Site L) q)))
    (A' : Z → Op (Site L) q),
    (∀ z, 0 ≤ c z) ∧
    (∀ z, Layered k r (ls z) ∧ ∀ m ∈ ls z, (∀ g ∈ m, PB g) ∨ (∀ g ∈ m, g.IsUnitary ∧ PW g)) ∧
    (∀ z, 𝒜 (A' z)) ∧
    A = ∑ z, (c z : ℂ) • (gprod (ls z).flatten * A' z * (gprod (ls z).flatten)ᴴ)

/-- Positive combinations of operators of the class, without layers. -/
theorem LayersBy.of_sum {E : Type} [Fintype E] {p : E → ℝ} (hp : ∀ e, 0 ≤ p e) {A : E → Op (Site L) q}
    (hA : ∀ e, 𝒜 (A e)) : LayersBy PB PW 𝒜 0 r (∑ e, (p e : ℂ) • A e) :=
  ⟨E, inferInstance, p, fun _ => [], A, hp, fun _ => ⟨⟨le_rfl, by simp⟩, by simp⟩, hA, by simp⟩

theorem LayersBy.mono (h : LayersBy PB PW 𝒜 k r A) (hk : k ≤ k') (hr : r ≤ r') (hB : ∀ g, PB g → PB' g)
    (hW : ∀ g, PW g → PW' g) (h𝒜 : ∀ A, 𝒜 A → ℬ A) : LayersBy PB' PW' ℬ k' r' A := by
  obtain ⟨Z, _, c, ls, A', hc, hls, hA', hA⟩ := h
  exact ⟨Z, _, c, ls, A', hc, fun z => ⟨(hls z).1.mono hk hr, fun m hm => ((hls z).2 m hm).imp
    (fun h g hg => hB g (h g hg)) fun h g hg => ⟨(h g hg).1, hW g (h g hg).2⟩⟩, fun z => h𝒜 _ (hA' z), hA⟩

/-- **Composition.** With `of_sum` this covers positive combinations: `0 + k` layers. -/
theorem LayersBy.trans (h : LayersBy PB PW ℬ k r A) (hℬ : ∀ A, ℬ A → LayersBy PB PW 𝒜 k' r A) :
    LayersBy PB PW 𝒜 (k + k') r A := by
  obtain ⟨Z, _, c, ls, A', hc, hls, hA', hA⟩ := h
  choose Z' hZ' c' ls' A'' hc' hls' hA'' hsum using fun z => hℬ _ (hA' z)
  refine ⟨Σ z, Z' z, inferInstance, fun x => c x.1 * c' x.1 x.2, fun x => ls x.1 ++ ls' x.1 x.2,
    fun x => A'' x.1 x.2, fun x => mul_nonneg (hc _) (hc' _ _), fun x => ⟨⟨?_, ?_⟩, ?_⟩,
    fun x => hA'' _ _, ?_⟩
  · rw [List.length_append]
    exact add_le_add (hls x.1).1.1 (hls' x.1 x.2).1.1
  · exact List.forall_mem_append.mpr ⟨(hls x.1).1.2, (hls' x.1 x.2).1.2⟩
  · exact List.forall_mem_append.mpr ⟨(hls x.1).2, (hls' x.1 x.2).2⟩
  · rw [hA, Fintype.sum_sigma]
    refine sum_congr rfl fun z _ => ?_
    rw [hsum z, Matrix.mul_sum, Matrix.sum_mul, smul_sum]
    refine sum_congr rfl fun z' _ => ?_
    rw [List.flatten_append, gprod_append, conjTranspose_mul (gprod _) (gprod _), Matrix.mul_smul,
      Matrix.smul_mul, smul_smul, Complex.ofReal_mul]
    simp only [Matrix.mul_assoc]

/-- The operations of one branch as layers, two for every round of disjoint patches. -/
theorem CircuitStages.Ops.OK.exists_layers {rounds : List (List (Finset (Site L)))}
    (hd : ∀ Ps ∈ rounds, Ps.Pairwise Disjoint) (hr : ∀ Ps ∈ rounds, ∀ P ∈ Ps, DiamLE P r)
    {x : Ops (Site L) q} (hx : x.OK PB PW) (hxr : x.map Prod.fst = rounds.flatten) :
    ∃ ls : List (List (Gate (Site L) q)), Layered (2 * rounds.length) r ls ∧
      (∀ m ∈ ls, (∀ g ∈ m, PB g) ∨ (∀ g ∈ m, g.IsUnitary ∧ PW g)) ∧
      gprod x.gates = gprod ls.flatten := by
  induction rounds generalizing x with
  | nil =>
    obtain rfl : x = [] := by simpa using hxr
    exact ⟨[], ⟨le_rfl, by simp⟩, by simp, rfl⟩
  | cons Ps rounds ih =>
    rw [List.forall_mem_cons] at hd hr
    obtain ⟨x₁, x₂, rfl, h1, h2⟩ := List.map_eq_append_iff.mp (hxr.trans List.flatten_cons)
    obtain ⟨hx₁, hx₂⟩ := List.forall_mem_append.mp hx
    obtain ⟨ls, h3, h4, h5⟩ := ih hd.2 hr.2 hx₂ h2
    obtain ⟨h6, h7, h8⟩ := Ops.OK.round hx₁ (h1 ▸ hd.1)
    have hP : ∀ t ∈ x₁, DiamLE t.1 r := fun t ht => hr.1 _ (h1 ▸ List.mem_map_of_mem ht)
    refine ⟨x₁.map (fun t => t.2.1) :: x₁.map (fun t => t.2.2) :: ls, ⟨?_, ?_⟩, ?_, ?_⟩
    · have := h3.1
      simp only [List.length_cons]
      omega
    · exact List.forall_mem_cons.mpr
        ⟨⟨h6, List.forall_mem_map.mpr fun t ht => (hP t ht).subset (hx₁ t ht).1⟩, List.forall_mem_cons.mpr
          ⟨⟨h7, List.forall_mem_map.mpr fun t ht => (hP t ht).subset (hx₁ t ht).2.2.1⟩, h3.2⟩⟩
    · exact List.forall_mem_cons.mpr ⟨.inl (List.forall_mem_map.mpr fun t ht => (hx₁ t ht).2.1),
        List.forall_mem_cons.mpr ⟨.inr (List.forall_mem_map.mpr fun t ht => (hx₁ t ht).2.2.2), h4⟩⟩
    · rw [Ops.gates, List.flatMap_append, gprod_append, List.flatten_cons, gprod_append, List.flatten_cons,
        gprod_append, ← h5, ← Matrix.mul_assoc, ← h8]
      rfl

/-- **From operations in an order to layers.** If the patches come in rounds of pairwise disjoint sets of
diameter at most `r`, every round gives two layers. -/
theorem ResolvedBy.layers {rounds : List (List (Finset (Site L)))}
    (hd : ∀ Ps ∈ rounds, Ps.Pairwise Disjoint) (hr : ∀ Ps ∈ rounds, ∀ P ∈ Ps, DiamLE P r)
    (h : ResolvedBy PB PW 𝒜 rounds.flatten A) : LayersBy PB PW 𝒜 (2 * rounds.length) r A := by
  obtain ⟨E, _, p, x, A', hp, hx, hA', hA⟩ := h.exists_branches
  choose ls h1 h2 h3 using fun e => (hx e).2.exists_layers hd hr (hx e).1
  exact ⟨E, _, p, ls, A', hp, fun e => ⟨h1 e, h2 e⟩, hA', by simpa only [h3] using hA⟩

end Layers

/-! ### Visits -/

section VisitStages
open Visits
variable {L q : ℕ} [NeZero L] {𝓑 : Type*} [Fintype 𝓑] [DecidableEq 𝓑] {π : Site L → 𝓑}
  {PB PW : Gate (Site L) q → Prop} {l₀ l ln lr : List (WGate L q)}
  {old new : ∀ b, Op {x // π x = b} q → Prop} {ρ : ∀ b, Op {x // π x = b} q} {A : Op (Site L) q}

/-- The gates `lr` and the input off the block `I` form one operator off the block. -/
theorem CircuitStages.wprod_conj_fiberOp {I : Finset 𝓑} (h1 : wprod l = wprod ln * wprod lr)
    (h3 : SupportedOn (tileSites π I)ᶜ (wprod lr)) (ρ : ∀ b, Op {x // π x = b} q) :
    wprod l * fiberOp π ρ * (wprod l)ᴴ =
      wprod ln * (fiberOpOn π I ρ * (wprod lr * fiberOpOn π Iᶜ ρ * (wprod lr)ᴴ)) * (wprod ln)ᴴ := by
  have hc : wprod lr * fiberOpOn π I ρ = fiberOpOn π I ρ * wprod lr :=
    (h3.commute (supportedOn_fiberOpOn π I ρ) disjoint_compl_left).eq
  rw [h1, fiberOp_eq_mul π I, conjTranspose_mul]
  calc wprod ln * wprod lr * (fiberOpOn π I ρ * fiberOpOn π Iᶜ ρ) * ((wprod lr)ᴴ * (wprod ln)ᴴ) =
      wprod ln * ((wprod lr * fiberOpOn π I ρ) * fiberOpOn π Iᶜ ρ * (wprod lr)ᴴ) * (wprod ln)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hc]; simp only [Matrix.mul_assoc]

/-- **One visit from one replacement.** Split the product into the gates `ln` reached from the block `I` and
the other gates `lr`, which act first and off the block (`ChangeOfScale.exists_block_split`). The marked gates
are those with center in the tiles `Dl`. Suppose that the input `Y₀` on the block can be replaced by the
inputs `Y e` and the marked gates can be deleted, at the cost of a weak change `B e` and a unitary `W e` on
the patch `Pt`, also in the presence of any factor `ω` off the block. Then the visit is possible. The
conclusion is the body of `VisitOKBy PB PW π l₀ old new ⟨I, Dl, Pt⟩`.

This is `ChangeOfScale.resolved_of_replacement` with properties in place of the size bound. -/
theorem resolvedBy_of_replacement {I Dl : Finset 𝓑} {Pt : Finset (Site L)} {mark : WGate L q → Prop}
    [DecidablePred mark] (hmark : ∀ e, mark e ↔ π e.center ∈ Dl) (h1 : wprod l = wprod ln * wprod lr)
    (h2 : wprod (l.filter fun e => ¬ mark e) = wprod (ln.filter fun e => ¬ mark e) * wprod lr)
    (h3 : SupportedOn (tileSites π I)ᶜ (wprod lr)) {Y₀ : Op (Site L) q} (hY₀ : fiberOpOn π I ρ = Y₀)
    {E : Type} [Fintype E] {p : E → ℝ} {B W : E → Gate (Site L) q} {Y : E → Op (Site L) q}
    (hp : ∀ e, 0 ≤ p e)
    (hBW : ∀ e, (B e).supp ⊆ Pt ∧ PB (B e) ∧ (W e).supp ⊆ Pt ∧ (W e).IsUnitary ∧ PW (W e))
    (hY : ∀ e, ∃ ρ' : ∀ b, Op {x // π x = b} q, (∀ b ∈ I, new b (ρ' b)) ∧ Y e = fiberOpOn π I ρ')
    (hrep : ∀ ω : Op (Site L) q, SupportedOn (tileSites π I)ᶜ ω →
      wprod ln * (Y₀ * ω) * (wprod ln)ᴴ =
        ∑ e, (p e : ℂ) • ((B e).op * (W e).op * wprod (ln.filter fun e => ¬ mark e) * (Y e * ω) *
          (wprod (ln.filter fun e => ¬ mark e))ᴴ * (W e).opᴴ * (B e).opᴴ)) :
    ResolvedBy PB PW (After π new ρ (· ∈ I) (· ∈ Dl) l) [Pt] (wprod l * fiberOp π ρ * (wprod l)ᴴ) := by
  choose ρ' hnew hρ' using hY
  -- the inputs after the operation `e`
  let ρe : E → ∀ b, Op {x // π x = b} q := fun e b => if b ∈ I then ρ' e b else ρ b
  have hin : ∀ e, fiberOpOn π I (ρe e) = Y e := fun e =>
    (fiberOpOn_congr π fun b hb => if_pos hb).trans (hρ' e).symm
  have hout : ∀ e, fiberOpOn π Iᶜ (ρe e) = fiberOpOn π Iᶜ ρ := fun e =>
    fiberOpOn_congr π fun b hb => if_neg (mem_compl.mp hb)
  have hk : keep π (· ∈ Dl) l = l.filter fun e => ¬ mark e := by
    rw [keep]
    exact List.filter_congr fun e _ => by simp [hmark]
  refine ResolvedBy.step (A' := fun e => wprod (keep π (· ∈ Dl) l) * fiberOp π (ρe e) *
    (wprod (keep π (· ∈ Dl) l))ᴴ) hp hBW (fun e => ⟨ρe e, fun b hb => ?_, fun b hb => if_neg hb, rfl⟩) ?_
  · have h4 : ρe e b = ρ' e b := if_pos hb
    rw [h4]
    exact hnew e b hb
  · rw [CircuitStages.wprod_conj_fiberOp h1 h3, hY₀,
      hrep _ ((h3.mul (supportedOn_fiberOpOn_compl π I ρ)).mul h3.conjTranspose)]
    refine sum_congr rfl fun e _ => ?_
    beta_reduce
    rw [hk, CircuitStages.wprod_conj_fiberOp h2 h3, hin, hout, conjTranspose_mul (B e).op]
    simp only [Matrix.mul_assoc]

omit [DecidableEq 𝓑] in
/-- **One stage.** The blocks of the visits are disjoint. The tiles in the blocks have inputs of the class
`old`, and all other tiles have inputs of the class `new` already. -/
theorem resolvedBy_stage {vs : List (Visit 𝓑 (Site L))} (hvs : ∀ w ∈ vs, VisitOKBy PB PW π l₀ old new w)
    (hd : vs.Pairwise fun w w' => Disjoint w.blk w'.blk) (hl : l.Sublist l₀)
    (hold : ∀ w ∈ vs, ∀ b ∈ w.blk, old b (ρ b)) (hnew : ∀ b, (∀ w ∈ vs, b ∉ w.blk) → new b (ρ b)) :
    ResolvedBy PB PW (State π new (keep π (fun b => ∃ w ∈ vs, b ∈ w.del) l)) (vs.map Visit.patch)
      (wprod l * fiberOp π ρ * (wprod l)ᴴ) := by
  induction vs generalizing l ρ with
  | nil => exact ⟨ρ, fun b => hnew b (by simp), by rw [keep_false (by simp)]⟩
  | cons w vs ih =>
    rw [List.forall_mem_cons] at hvs hold
    obtain ⟨hw, hd'⟩ := List.pairwise_cons.mp hd
    refine ResolvedBy.append (Ps := [w.patch]) (hvs.1 l hl ρ hold.1) ?_
    rintro _ ⟨ρ₁, h1, h2, rfl⟩
    have h3 := ih hvs.2 hd' ((keep_sublist (π := π) (· ∈ w.del) l).trans hl) (ρ := ρ₁)
      (fun w' hw' b hb => by
        rw [h2 b fun hb' => disjoint_left.mp (hw w' hw') hb' hb]
        exact hold.2 w' hw' b hb)
      (fun b hb => by
        by_cases hbw : b ∈ w.blk
        · exact h1 b hbw
        · rw [h2 b hbw]
          exact hnew b (List.forall_mem_cons.mpr ⟨hbw, hb⟩))
    have e : (fun b => b ∈ w.del ∨ ∃ w' ∈ vs, b ∈ w'.del) = fun b => ∃ w' ∈ w :: vs, b ∈ w'.del := by
      funext b; simp
    rwa [keep_keep, e] at h3

omit [DecidableEq 𝓑] in
/-- **The induction over the stages.** Every stage changes the input of every tile once, from the class
`good (j + 1)` to the class `good j`. -/
theorem resolvedBy_stages {good : ℕ → ∀ b, Op {x // π x = b} q → Prop} {N : ℕ}
    {stages : List (List (Visit 𝓑 (Site L)))}
    (hvs : ∀ vs ∈ stages, ∀ w ∈ vs, ∀ j < N, VisitOKBy PB PW π l₀ (good (j + 1)) (good j) w)
    (hd : ∀ vs ∈ stages, vs.Pairwise fun w w' => Disjoint w.blk w'.blk)
    (hcov : ∀ vs ∈ stages, ∀ b, ∃ w ∈ vs, b ∈ w.blk) (hN : stages.length ≤ N) (hl : l.Sublist l₀)
    (hA : State π (good stages.length) l A) :
    ResolvedBy PB PW (State π (good 0) (keep π (fun b => ∃ w ∈ stages.flatten, b ∈ w.del) l))
      (stages.flatten.map Visit.patch) A := by
  induction stages generalizing l A with
  | nil => rwa [keep_false (by simp)]
  | cons vs stages ih =>
    rw [List.forall_mem_cons] at hvs hd hcov
    rw [List.length_cons] at hN hA
    obtain ⟨ρ, hρ, rfl⟩ := hA
    rw [List.flatten_cons, List.map_append]
    refine ResolvedBy.append (resolvedBy_stage (fun w hw => hvs.1 w hw stages.length (by omega)) hd.1 hl
      (fun w _ b _ => hρ b) fun b hb => ?_) fun A' hA' => ?_
    · obtain ⟨w, hw, h⟩ := hcov.1 b
      exact absurd h (hb w hw)
    · have h2 := ih hvs.2 hd.2 hcov.2 (by omega) ((keep_sublist (π := π) _ l).trans hl) hA'
      have e : (fun b => (∃ w ∈ vs, b ∈ w.del) ∨ ∃ w ∈ stages.flatten, b ∈ w.del) =
          fun b => ∃ w ∈ vs ++ stages.flatten, b ∈ w.del := by
        funext b; simp [or_and_right, exists_or]
      rwa [keep_keep, e] at h2

end VisitStages

/-! ### The nine stages and the final stage -/

section Torus
open Visits Blocks ChangeOfScale

namespace CircuitStages
variable {L n : ℕ} [NeZero L] (hn : 1 ≤ n)

/-- The rounds of patches: four for each of the nine stages, and one for the final stage. These are the rounds
of `ChangeOfScale.rounds` without the conversion stage. -/
def stageRounds : List (List (Finset (Site L))) :=
  (threes.flatMap fun i => twos.map fun j => (labelsOf n i j).map (patchOf hn 2)) ++
    [(univ : Finset (Fin n × Fin n)).toList.map (patchOf hn 0)]

theorem stageRounds_subset : stageRounds (L := L) hn ⊆ rounds hn := List.subset_append_right _ _

theorem length_stageRounds : (stageRounds (L := L) hn).length = 37 := by
  simp only [stageRounds, List.length_append, List.length_map, List.length_flatMap, length_twos,
    List.length_singleton]
  decide

theorem stageRounds_flatten : (stageRounds (L := L) hn).flatten =
    (mainStages hn).flatten.map Visit.patch ++ (finalVisits hn).map Visit.patch := by
  simp only [stageRounds, mainStages, finalVisits, stageLabels, List.flatten_append, List.map_flatten,
    List.map_map, Function.comp_def, List.flatMap_def, List.flatten_flatten, List.flatten_singleton]

end CircuitStages

open CircuitStages in
/-- **The stages of the change of scale with circuits (part H3).** -/
theorem stages (q : ℕ) : StagesStatement q := by
  intro L n _ hn hn6 PB PW good final l₀ A r hr hmain hfin hA
  -- the nine stages
  have h1 : ResolvedBy PB PW (State (cell hn) (good 0) []) ((mainStages hn).flatten.map Visit.patch) A := by
    have hlen : (mainStages (L := L) hn).length = 9 := by simp [mainStages, length_threes]
    have h := resolvedBy_stages (good := good) (N := 9) (stages := mainStages hn)
      (fun vs hvs w hw j hj => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hvs
        obtain ⟨b₀, -, rfl⟩ := List.mem_map.mp hw
        exact hmain b₀ j hj)
      (fun vs hvs => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hvs
        exact (stage_blocks hn hn6 (mem_threes.mp hi) fun b₀ => {b₀}).1)
      (fun vs hvs => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hvs
        exact (stage_blocks hn hn6 (mem_threes.mp hi) fun b₀ => {b₀}).2)
      hlen.le (List.Sublist.refl l₀) (by rwa [hlen])
    -- every gate has been deleted
    rwa [keep_true fun b => ?_] at h
    have h3 : (residue 3 b).1 < 3 ∧ (residue 3 b).2 < 3 :=
      ⟨Nat.mod_lt _ (by norm_num), Nat.mod_lt _ (by norm_num)⟩
    exact ⟨_, List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨residue 3 b, mem_threes.mpr h3, rfl⟩,
      List.mem_map.mpr ⟨b, (mem_stageLabels h3).mpr rfl, rfl⟩⟩, mem_singleton_self b⟩
  -- the final stage
  have h2 : ∀ A, State (cell hn) (good 0) [] A →
      ResolvedBy PB PW (State (cell hn) final []) ((finalVisits hn).map Visit.patch) A := by
    rintro _ ⟨ρ, hρ, rfl⟩
    refine resolvedBy_stage (vs := finalVisits hn) (l₀ := []) (l := []) (fun w hw => ?_) ?_
      (List.Sublist.refl []) (fun w _ b _ => hρ b) fun b hb => ?_
    · obtain ⟨b, -, rfl⟩ := List.mem_map.mp hw
      exact hfin b
    · rw [finalVisits, List.pairwise_map]
      exact (nodup_toList _).pairwise_of_forall_ne fun b _ b' _ hne => disjoint_singleton.mpr hne
    · exact absurd (mem_singleton_self b) (hb _ (List.mem_map_of_mem (mem_toList.mpr (mem_univ b))))
  -- the rounds
  have h3 := h1.append h2
  rw [← stageRounds_flatten] at h3
  have h4 := h3.layers (fun Ps hPs => rounds_disjoint hn hn6 Ps (stageRounds_subset hn hPs))
    fun Ps hPs => rounds_diam hn hr Ps (stageRounds_subset hn hPs)
  rwa [length_stageRounds] at h4

end Torus

/-! ### Separating the unitaries of a branch -/

namespace CircuitStages

section Algebra
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {PB PW : Gate V q → Prop}

/-- **Separating the unitaries, algebra.** Every layer of `ls` consists of weak changes or of unitaries. The
weak changes are moved to the left, through the product of `us` and through the unitary layers before them. -/
theorem exists_separation {us ls : List (List (Gate V q))}
    (hls : ∀ m ∈ ls, (∀ g ∈ m, PB g) ∨ (∀ g ∈ m, g.IsUnitary ∧ PW g)) :
    ∃ ws vs : List (List (Gate V q)),
      gprod us.flatten * gprod ls.flatten = gprod ws.flatten * gprod (us ++ vs).flatten ∧
      vs.Sublist ls ∧ (∀ g ∈ vs.flatten, g.IsUnitary ∧ PW g) ∧ ws.length + vs.length = ls.length ∧
      ∀ w ∈ ws, ∃ m ∈ ls, ∃ vs', vs' <+: vs ∧ (∀ g ∈ m, PB g) ∧
        w = m.map (Gate.push (us ++ vs').flatten) := by
  induction ls generalizing us with
  | nil => exact ⟨[], [], by simp, .slnil, by simp, rfl, by simp⟩
  | cons m ls ih =>
    obtain ⟨hm, hls'⟩ := List.forall_mem_cons.mp hls
    rcases hm with hm | hm
    · obtain ⟨ws, vs, h1, h2, h3, h4, h5⟩ := ih (us := us) hls'
      refine ⟨m.map (Gate.push us.flatten) :: ws, vs, ?_, h2.cons m, h3, ?_, List.forall_mem_cons.mpr
        ⟨⟨m, List.mem_cons_self, [], List.nil_prefix, hm, by rw [List.append_nil]⟩, fun w hw => ?_⟩⟩
      · rw [List.flatten_cons, gprod_append, List.flatten_cons, gprod_append, gprod_map_push, mul_assoc _ _
          (gprod (us ++ vs).flatten), ← h1]
        simp only [mul_assoc, ginv_mul_gprod_mul]
      · rw [List.length_cons, List.length_cons]; omega
      · obtain ⟨m', hm', h6⟩ := h5 w hw
        exact ⟨m', List.mem_cons_of_mem _ hm', h6⟩
    · obtain ⟨ws, vs, h1, h2, h3, h4, h5⟩ := ih (us := us ++ [m]) hls'
      have e : ∀ vs', us ++ [m] ++ vs' = us ++ m :: vs' := fun vs' => by simp
      refine ⟨ws, m :: vs, ?_, h2.cons₂ m, ?_, ?_, fun w hw => ?_⟩
      · rw [← e, ← h1, List.flatten_cons, gprod_append, ← mul_assoc, List.flatten_append, gprod_append,
          List.flatten_singleton]
      · rw [List.flatten_cons]
        exact List.forall_mem_append.mpr ⟨hm, h3⟩
      · rw [List.length_cons, List.length_cons]; omega
      · obtain ⟨m', hm', vs', h6, h7, h8⟩ := h5 w hw
        exact ⟨m', List.mem_cons_of_mem _ hm', m :: vs', List.cons_prefix_cons.mpr ⟨rfl, h6⟩, h7,
          by rw [h8, e]⟩

end Algebra

section Geometry
open TorusGeometry Blocks ChangeOfScale
variable {L n q : ℕ} [NeZero L]

omit [NeZero L] in
/-- The number of tiles at distance at most `j`. -/
theorem card_around_le_sq (j : ℕ) (b : Fin n × Fin n) : #(around j b) ≤ (2 * j + 1) ^ 2 := by
  have hn : 1 ≤ n := (Nat.zero_le _).trans_lt b.1.2
  have h : #(around j b) ≤
      #(({k ∈ range n | arcDist n b.1 k ≤ j}) ×ˢ ({k ∈ range n | arcDist n b.2 k ≤ j})) := by
    refine card_le_card_of_injOn (fun b' => ((b'.1 : ℕ), (b'.2 : ℕ))) (fun b' hb' => ?_)
      fun b' _ b'' _ h => ?_
    · have h := (mem_around.mp hb').symm
      simp only [coe_product, coe_filter, Set.mem_prod, Set.mem_setOf_eq, mem_range]
      exact ⟨⟨b'.1.2, h.1⟩, b'.2.2, h.2⟩
    · simp only [Prod.mk.injEq] at h
      exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  rw [card_product] at h
  exact h.trans ((Nat.mul_le_mul (card_arcDist_le hn _ j) (card_arcDist_le hn _ j)).trans_eq (sq _).symm)

/-- Every patch contains the tile in its middle. -/
theorem patchOf_zero_subset (hn : 1 ≤ n) (j : ℕ) (b : Fin n × Fin n) :
    patchOf (L := L) hn 0 b ⊆ patchOf hn j b := fun x hx => by
  rw [mem_patchOf, (mem_patchOf_zero hn).mp hx]
  exact Close.refl j b

/-- **Layers of conjugated gates.** Conjugate the gates of a disjoint layer by the product of `U`, whose cones
have radius at most `R`. The new gates commute, but their supports overlap. If every old support contains a
tile and has diameter at most `r`, then `(2 j + 1)²` disjoint layers suffice, where `2 (r + R) ≤ j (L / n)`:
the tiles in the old supports are different, and those of two overlapping gates are at most `j` steps
apart. -/
theorem exists_layers_push (hn : 1 ≤ n) (hL : 1 ≤ L / n) {U m : List (Gate (Site L) q)} {R r j : ℕ}
    (hU : ∀ Z, cone U.reverse Z ⊆ nbhd Z R) (hm : DisjointLayer m) (hr : ∀ g ∈ m, DiamLE g.supp r)
    (hfat : ∀ g ∈ m, ∃ b, patchOf hn 0 b ⊆ g.supp) (hj : 2 * (r + R) ≤ j * (L / n)) :
    ∃ ls : List (List (Gate (Site L) q)), Layered ((2 * j + 1) ^ 2) (r + 2 * R) ls ∧
      ls.flatten.Perm (m.map (Gate.push U)) ∧ gprod ls.flatten = gprod (m.map (Gate.push U)) := by
  classical
  set gs := m.map (Gate.push U) with hgs
  have hlen : gs.length = m.length := List.length_map _
  let G : Fin gs.length → Gate (Site L) q := fun i => m.get (i.cast hlen)
  have hG : ∀ i, G i ∈ m := fun i => List.get_mem _ _
  have hget : ∀ i, (gs.get i).supp = cone U.reverse (G i).supp := fun i => by simp [hgs, G]
  -- one site in a tile inside every support
  have hx : ∀ i, ∃ x : Site L, patchOf hn 0 (cell hn x) ⊆ (G i).supp := fun i => by
    obtain ⟨b, hb⟩ := hfat _ (hG i)
    have h1 : 0 < Fintype.card {x : Site L // cell hn x = b} :=
      (Nat.one_le_pow 2 _ hL).trans (TileCodes.le_card_fiber_cell hn b)
    obtain ⟨⟨x, rfl⟩⟩ := Fintype.card_pos_iff.mp h1
    exact ⟨x, hb⟩
  choose x hx using hx
  have hx' : ∀ i, x i ∈ (G i).supp := fun i => hx i ((mem_patchOf_zero hn).mpr rfl)
  have hinj : Function.Injective fun i => cell hn (x i) := fun i i' h => by
    by_contra hne
    have hd : Disjoint (G i).supp (G i').supp := by
      have h1 := List.pairwise_iff_get.mp hm
      rcases lt_or_gt_of_ne hne with h2 | h2
      · exact h1 _ _ h2
      · exact (h1 _ _ h2).symm
    exact disjoint_left.mp hd (hx' i) (hx i' ((mem_patchOf_zero hn).mpr h))
  -- the number of overlaps
  have hD : ∀ i : Fin gs.length, #{i' : Fin gs.length | i' ≠ i ∧
      ¬ Disjoint (gs.get i).supp (gs.get i').supp} ≤ (2 * j + 1) ^ 2 - 1 := fun i => by
    have h1 : #((around j (cell hn (x i))).erase (cell hn (x i))) ≤ (2 * j + 1) ^ 2 - 1 := by
      rw [card_erase_of_mem (mem_around.mpr (Close.refl j _))]
      exact Nat.sub_le_sub_right (card_around_le_sq j _) 1
    refine (card_le_card_of_injOn (fun i' => cell hn (x i')) (fun i' hi' => ?_) hinj.injOn).trans h1
    obtain ⟨hne, hmeet⟩ := (mem_filter.mp hi').2
    refine mem_erase.mpr ⟨fun h => hne (hinj h), mem_around.mpr (close_cell_of_dist_le hn ?_)⟩
    rw [hget, hget] at hmeet
    obtain ⟨y, hy, hy'⟩ := not_disjoint_iff.mp hmeet
    obtain ⟨z, hz, hzy⟩ := mem_nbhd.mp (hU _ hy)
    obtain ⟨z', hz', hzy'⟩ := mem_nbhd.mp (hU _ hy')
    have h2 := hr _ (hG i) _ hz _ (hx' i)
    have h3 := hr _ (hG i') _ (hx' i') _ hz'
    have h4 := Site.dist_triangle (x i') z' y
    have h5 := Site.dist_triangle y z (x i)
    have h6 := Site.dist_triangle (x i') y (x i)
    rw [Site.dist_comm z y] at hzy
    omega
  obtain ⟨ls, h1, h2, h3, h4, -⟩ := exists_layers_of_commute (List.pairwise_map.mpr
    (hm.imp fun hd => Gate.commute_push (Gate.commute hd) U)) hD
  refine ⟨ls, ⟨h1.trans_le ?_, fun m' hm' => ⟨(h2 m' hm').1, fun g hg => ?_⟩⟩, h3, h4⟩
  · rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))]
  · obtain ⟨g', hg', rfl⟩ := List.mem_map.mp ((h2 m' hm').2.subset hg)
    exact GateCalculus.diamLE_mono ((hr g' hg').nbhd R) (hU g'.supp) le_rfl

/-- Sort every list of a list into layers. -/
theorem exists_layers_flatten {N d : ℕ} {ws : List (List (Gate (Site L) q))}
    (h : ∀ w ∈ ws, ∃ ls : List (List (Gate (Site L) q)), Layered N d ls ∧ ls.flatten.Perm w ∧
      gprod ls.flatten = gprod w) :
    ∃ ls : List (List (Gate (Site L) q)), Layered (ws.length * N) d ls ∧ ls.flatten.Perm ws.flatten ∧
      gprod ls.flatten = gprod ws.flatten := by
  induction ws with
  | nil => exact ⟨[], ⟨by simp, by simp⟩, by simp, rfl⟩
  | cons w ws ih =>
    obtain ⟨⟨ls, h1, h2, h3⟩, h'⟩ := List.forall_mem_cons.mp h
    obtain ⟨ls', h4, h5, h6⟩ := ih h'
    refine ⟨ls ++ ls', ⟨?_, List.forall_mem_append.mpr ⟨h1.2, h4.2⟩⟩, ?_, ?_⟩
    · rw [List.length_append, List.length_cons, add_mul, one_mul, add_comm]
      exact add_le_add h4.1 h1.1
    · rw [List.flatten_append, List.flatten_cons]
      exact h2.append h5
    · rw [List.flatten_append, gprod_append, h3, h6, List.flatten_cons, gprod_append]

end Geometry

end CircuitStages

section Separated
open Blocks CircuitStages
variable {L n q : ℕ} [NeZero L] {PB PW : Gate (Site L) q → Prop} {𝒜 : Op (Site L) q → Prop}
  {us ls : List (List (Gate (Site L) q))} {k r R₀ j : ℕ} {A : Op (Site L) q}

/-- **Separating the unitaries of a branch.** Let `ls` be the layers of a branch, as in the conclusion of
`stages`: at most `k` layers of diameter at most `r`, each of weak changes with `PB` or of unitaries with
`PW`. Let `us` be a list of gates whose cones have radius at most `R₀`, for example `R₀ = k₀ ρ₀` for
`Layered k₀ ρ₀ us` (`Layered.cone_reverse_subset_nbhd`). Suppose that the support of every weak change
contains a tile (`patchOf_zero_subset` for the patches `patchOf hn i b`). Then `us ls = ws (us vs)`, where
* `vs` are the unitary layers of `ls`,
* every gate of `ws` is a weak change `g` of `ls`, conjugated by `us` and by the layers of `vs` before `g`.

With the frame radius `R = R₀ + k r` and the tile side `L / n`, the gates of `ws` form at most `k (2 j + 1)²`
disjoint layers of diameter at most `r + 2 R`, for every `j` with `2 (r + R) ≤ j (L / n)`. -/
theorem exists_separated_layers (hn : 1 ≤ n) (hL : 1 ≤ L / n)
    (hus : ∀ Z, cone us.flatten.reverse Z ⊆ nbhd Z R₀) (hls : Layered k r ls)
    (hP : ∀ m ∈ ls, (∀ g ∈ m, PB g) ∨ (∀ g ∈ m, g.IsUnitary ∧ PW g))
    (hfat : ∀ g, PB g → ∃ b, patchOf hn 0 b ⊆ g.supp) (hj : 2 * (r + (R₀ + k * r)) ≤ j * (L / n)) :
    ∃ ws vs : List (List (Gate (Site L) q)),
      gprod us.flatten * gprod ls.flatten = gprod ws.flatten * gprod (us ++ vs).flatten ∧
      vs.Sublist ls ∧ Layered k r vs ∧ (∀ g ∈ vs.flatten, g.IsUnitary ∧ PW g) ∧
      Layered (k * (2 * j + 1) ^ 2) (r + 2 * (R₀ + k * r)) ws ∧
      ∀ w ∈ ws.flatten, ∃ g ∈ ls.flatten, ∃ vs', vs' <+: vs ∧ PB g ∧
        w = Gate.push (us ++ vs').flatten g := by
  obtain ⟨ws, vs, h1, h2, h3, h4, h5⟩ := exists_separation (us := us) hP
  have hsub : ∀ {vs'}, vs'.Sublist ls → Layered k r vs' := fun h =>
    ⟨h.length_le.trans hls.1, fun l hl => hls.2 l (h.subset hl)⟩
  obtain ⟨ws', h6, h7, h8⟩ := exists_layers_flatten (ws := ws) fun w hw => by
    obtain ⟨m, hm, vs', h9, h10, rfl⟩ := h5 w hw
    refine exists_layers_push hn hL (R := R₀ + k * r) (r := r) (j := j) (fun Z => ?_) (hls.2 m hm).1
      (hls.2 m hm).2 (fun g hg => hfat g (h10 g hg)) hj
    rw [List.flatten_append, List.reverse_append, cone_append, add_comm, ← nbhd_nbhd]
    exact (hus _).trans (nbhd_mono ((hsub (h9.sublist.trans h2)).cone_reverse_subset_nbhd Z) le_rfl)
  refine ⟨ws', vs, h1.trans (by rw [h8]), h2, hsub h2, h3, h6.mono (Nat.mul_le_mul_right _ ?_) le_rfl,
    fun w hw => ?_⟩
  · exact (Nat.le_add_right _ _).trans (h4.trans_le hls.1)
  · obtain ⟨w', hw', hw⟩ := List.mem_flatten.mp (h7.mem_iff.mp hw)
    obtain ⟨m, hm, vs', h9, h10, rfl⟩ := h5 w' hw'
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hw
    exact ⟨g, List.mem_flatten.mpr ⟨m, hm, hg⟩, vs', h9, h10 g hg, rfl⟩

/-- **Separating the unitaries of all branches.** The frame `us` acts after the operations. In every branch
the weak changes are moved to the left of `us` and of the unitaries `vs`, as in `exists_separated_layers`. -/
theorem LayersBy.separate (h : LayersBy PB PW 𝒜 k r A) (hn : 1 ≤ n) (hL : 1 ≤ L / n)
    (hus : ∀ Z, cone us.flatten.reverse Z ⊆ nbhd Z R₀)
    (hfat : ∀ g, PB g → ∃ b, patchOf hn 0 b ⊆ g.supp) (hj : 2 * (r + (R₀ + k * r)) ≤ j * (L / n)) :
    ∃ (Z : Type) (_ : Fintype Z) (c : Z → ℝ) (ws vs : Z → List (List (Gate (Site L) q)))
      (A' : Z → Op (Site L) q), (∀ z, 0 ≤ c z) ∧
      (∀ z, Layered k r (vs z) ∧ ∀ g ∈ (vs z).flatten, g.IsUnitary ∧ PW g) ∧
      (∀ z, Layered (k * (2 * j + 1) ^ 2) (r + 2 * (R₀ + k * r)) (ws z) ∧
        ∀ w ∈ (ws z).flatten, ∃ g vs', vs' <+: vs z ∧ PB g ∧ w = Gate.push (us ++ vs').flatten g) ∧
      (∀ z, 𝒜 (A' z)) ∧
      gprod us.flatten * A * (gprod us.flatten)ᴴ =
        ∑ z, (c z : ℂ) • (gprod ((ws z).flatten ++ (us ++ vs z).flatten) * A' z *
          (gprod ((ws z).flatten ++ (us ++ vs z).flatten))ᴴ) := by
  obtain ⟨Z, _, c, ls, A', hc, hls, hA', hA⟩ := h
  choose ws vs h1 _ h3 h4 h5 h6 using fun z =>
    exists_separated_layers hn hL hus (hls z).1 (hls z).2 hfat hj
  refine ⟨Z, inferInstance, c, ws, vs, A', hc, fun z => ⟨h3 z, h4 z⟩, fun z => ⟨h5 z, fun w hw => ?_⟩,
    hA', ?_⟩
  · obtain ⟨g, -, vs', h7⟩ := h6 z w hw
    exact ⟨g, vs', h7⟩
  · rw [hA, Matrix.mul_sum, Matrix.sum_mul]
    refine sum_congr rfl fun z _ => ?_
    rw [gprod_append, ← h1 z, conjTranspose_mul (gprod us.flatten) (gprod _), Matrix.mul_smul,
      Matrix.smul_mul]
    simp only [Matrix.mul_assoc]

end Separated

end GibbsDepth
