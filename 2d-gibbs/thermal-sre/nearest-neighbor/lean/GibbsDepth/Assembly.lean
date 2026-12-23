import GibbsDepth.AssemblyAux

/-!
# Section 11.4: the assembly on the original sites

This file proves Proposition 8 as an abstract theorem. The amplitude, the cuts, the linked operations, the
relative orders and the supports are given by hypotheses, and the conclusion is an exact resolution
`BranchSum` of `A A†`. There are no pockets in this version: every good disk supplies one maximally mixed
spin when it is inserted.

**The data.**
* `CutPass`: one pass of disjoint cuts, with the exact cut identity (251), the linked operations of
  Proposition 10, the relative order (236), (237), and the cost of moving a change to the output.
* `CutPass.Fresh`: the insertion of the inside of a cut, with the hypotheses of `InsertionPatch`.
* `DiskPass`: the first pass. There is one disk at every junction of the mesh, and the reference is a positive
  combination of the weights of opened disks. `DiskPass.opened` is the amplitude with opened disks.
* `CorridorPass`: the second pass, for one exceptional set `exc` of junctions and one choice of replacements.
  The corridors are indexed by `Tested exc`, the edges without an end in `exc`. The reference is a positive
  combination of products over the two sides, and the outside amplitude splits over the components.

**The proof.**
* `CutPass.exists_resolution`: the consequence of one pass. Lemma 14 replaces every good cut by its reference
  and a weak change at the output. The exceptional cuts form separated groups.
* `CutPass.X_conj`: the insides of the good cuts are independent of everything else. The operations of the
  exceptional cuts move into the source.
* `CutPass.insert`: one row of insertions, in three layers.
* `CorridorPass.source`: the sources split over the components of the squares and take one layer.
* `CorridorPass.prepared`: the second pass in `c₂ + 4` layers.
* `DiskPass.source_eq`: the source of the first pass is a partial trace of the opened density, Eq. (221).
* `assembly`: the result, with `c₁ + c₂ + 8` layers. With disjoint cones in the first pass, `c₁ = 1`, this is
  `c₂ + 9`.

The tools are in `AssemblyAux.lean`.
-/

noncomputable section
open Matrix Finset CkgGap
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace GibbsDepth

/-! ### The data -/

namespace Assembly

/-- The matrix `X = (∏ u)† (∏ T) (R_O ∏ R_in)`. The changes at the copies are moved to the output by the
similarity with `X`. -/
def frame {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {I : Type*} [Fintype I] (u T : I → Op V q)
    (RO : Op V q) (Rin : I → Op V q) : Op V q :=
  (cprod univ u)ᴴ * cprod univ T * (RO * cprod univ Rin)

/-- If all factors are ordered products of gates, then so is `X`. With `transport_of_gprod` this gives the
field `CutPass.transport` from the cones and the costs of the gates. -/
theorem frame_eq_gprod {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {I : Type*} [Fintype I]
    {u T Rin : I → Op V q} {RO : Op V q} {lu lT lin : I → List (Gate V q)} {lO : List (Gate V q)}
    (hc : ∀ i j, i ≠ j → Commute (u i) (u j)) (hu : ∀ i, (u i)ᴴ = gprod (lu i))
    (hT : ∀ i, T i = gprod (lT i)) (hO : RO = gprod lO) (hin : ∀ i, Rin i = gprod (lin i)) :
    frame u T RO Rin = gprod ((univ : Finset I).toList.flatMap lu ++ (univ : Finset I).toList.flatMap lT ++
      (lO ++ (univ : Finset I).toList.flatMap lin)) := by
  have key : ∀ {f : I → Op V q} {l : I → List (Gate V q)}, (∀ i, f i = gprod (l i)) →
      cprod univ f = gprod ((univ : Finset I).toList.flatMap l) := fun {f l} h => by
    rw [cprod_congr fun i _ => h i, cprod, List.flatMap, gprod_flatten, List.map_map]
    rfl
  rw [frame, conjTranspose_cprod hc, key hu, key hT, key hin, hO]
  simp only [gprod_append]

end Assembly

open Assembly

/-- **One pass of disjoint cuts**, Eqs. (235)-(238). The cut `i` separates its inside `N i` from the rest. The
matrices of the cut act on the neighborhood `zone i` of the cut. After the cuts the amplitude `A` is a product
`R = RO * ∏ Rin i` of an outside factor and one factor on every inside.

* `cut` is Eq. (251) for simultaneous cuts, `(∏ u i) A = R ∏ g i`.
* `linked` is Proposition 10, `T i R K i = R g i`, with `K i = √Q D⁻¹` in the notation of Eq. (223).
* `order_le`, `le_order` are Eqs. (236) and (237): `K i (K i)†` agrees with the reference `S i` in relative
  order, up to `δ`.
* `transport`: the similarity by `X = (∏ u)† (∏ T) R` moves an operator on `zone i` to an operator on
  `cone i` and increases the norm at most by the factor `e^Λ`.
* The cones of different cuts with the same color are disjoint. With `c = 1` all cones are disjoint. -/
structure CutPass (V : Type*) [Fintype V] [DecidableEq V] (q : ℕ) (I : Type*) [Fintype I] (δ Λ : ℝ)
    (c : ℕ) where
  /-- The amplitude. -/
  A : Op V q
  /-- The inside of the cut. -/
  N : I → Finset V
  /-- The neighborhood of the cut. -/
  zone : I → Finset V
  /-- The region of the transported changes. -/
  cone : I → Finset V
  /-- The cut rotation. -/
  u : I → Op V q
  /-- The ratio at the cut. -/
  g : I → Op V q
  /-- The physical operation. -/
  T : I → Op V q
  /-- The copy multiplier `√Q D⁻¹`. -/
  K : I → Op V q
  /-- The reference for the outside weight. -/
  S : I → Op V q
  /-- The outside amplitude. -/
  RO : Op V q
  /-- The inside amplitudes. -/
  Rin : I → Op V q
  color : I → Fin c
  disjoint : ∀ i j, i ≠ j → Disjoint (zone i ∪ N i) (zone j ∪ N j)
  zone_subset : ∀ i, zone i ⊆ cone i
  cone_disjoint : ∀ i j, i ≠ j → color i = color j → Disjoint (cone i) (cone j)
  supp_u : ∀ i, SupportedOn (zone i) (u i)
  unitary_u : ∀ i, u i ∈ unitary (Op V q)
  supp_g : ∀ i, SupportedOn (zone i) (g i)
  isUnit_g : ∀ i, IsUnit (g i)
  supp_T : ∀ i, SupportedOn (zone i) (T i)
  isUnit_T : ∀ i, IsUnit (T i)
  supp_K : ∀ i, SupportedOn (zone i) (K i)
  supp_S : ∀ i, SupportedOn (zone i \ N i) (S i)
  supp_RO : ∀ i, SupportedOn (N i)ᶜ RO
  isUnit_RO : IsUnit RO
  supp_Rin : ∀ i, SupportedOn (N i) (Rin i)
  isUnit_Rin : ∀ i, IsUnit (Rin i)
  cut : cprod univ u * A = RO * cprod univ Rin * cprod univ g
  linked : ∀ i, T i * (RO * cprod univ Rin) * K i = RO * cprod univ Rin * g i
  order_le : ∀ i, ((1 - δ : ℝ) : ℂ) • S i ≤ K i * (K i)ᴴ
  le_order : ∀ i, K i * (K i)ᴴ ≤ ((1 + δ : ℝ) : ℂ) • S i
  transport : ∀ i (F : Op V q), SupportedOn (zone i) F →
    SupportedOn (cone i) (frame u T RO Rin * F * (frame u T RO Rin)⁻¹) ∧
      ‖frame u T RO Rin * F * (frame u T RO Rin)⁻¹‖ ≤ Real.exp Λ * ‖F‖

namespace CutPass

/-- The inside of the cut `i` is a multiple of a density `m`, and `T i` inserts it as in Section 11.4. The
sites in `G` are temporary, and those in `R` hold maximally mixed spins at the input. -/
def Fresh {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {I : Type*} [Fintype I] {δ Λ : ℝ} {c : ℕ}
    (P : CutPass V q I δ Λ c) (i : I) (G R : Finset V) (η : ℝ) : Prop :=
  ∃ (t : ℝ) (m : Op V q) (H ε : ℝ), 0 ≤ t ∧ P.Rin i * (P.Rin i)ᴴ = (t : ℂ) • m ∧
    InsertionPatch (P.N i) (P.zone i ∩ P.N i) G (P.zone i \ P.N i) R m (P.T i) H ε η

theorem Fresh.mono {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {I : Type*} [Fintype I] {δ Λ : ℝ} {c : ℕ}
    {P : CutPass V q I δ Λ c} {i : I} {G R : Finset V} {η η' : ℝ} (h : P.Fresh i G R η) (hη : η ≤ η')
    (hη' : η' ≤ 1 / 2) : P.Fresh i G R η' := by
  obtain ⟨t, m, H, ε, ht, hm, hI⟩ := h
  exact ⟨t, m, H, ε, ht, hm, { hI with small := hI.small.trans hη, half := hη' }⟩

end CutPass

section Passes
variable {L : ℕ} [NeZero L] {q : ℕ} {n : ℕ} [NeZero n]

/-- **First pass: the disks.** The cut `v` surrounds the disk at the junction `v` of the mesh. A disk can be
replaced by an opened disk that uses only the sites `used v`. The other sites of `N v` stay free, and one of
them, `x₀ v`, will hold a maximally mixed spin.

* `S_eq`: the reference `S v` is a positive combination of the outside weights of the replaced amplitudes
  `M v ξ`, as in Eqs. (220)-(222).
* `fresh`: the original disk is inserted with the used sites as temporary sites.
* `squares`: the disk and the cut lie in the four squares around the junction. The function `sq` gives the
  square of a site. -/
structure DiskPass (q : ℕ) (sq : Site L → Vtx n) (δ Λ : ℝ) (c : ℕ) (η : ℝ) (ρ : ℕ) extends
    CutPass (Site L) q (Vtx n) δ Λ c where
  /-- The sites of an opened disk. -/
  used : Vtx n → Finset (Site L)
  /-- The site of the mixed spin. -/
  x₀ : Vtx n → Site L
  /-- The replacements of the disk. -/
  Ξ : Vtx n → Type
  [fintype_Ξ : ∀ v, Fintype (Ξ v)]
  /-- The weights of the replacements. -/
  a : ∀ v, Ξ v → ℝ
  /-- The amplitudes of the replacements. -/
  M : ∀ v, Ξ v → Op (Site L) q
  a_nonneg : ∀ v ξ, 0 ≤ a v ξ
  supp_M : ∀ v ξ, SupportedOn (used v) (M v ξ)
  zone_inter_subset : ∀ v, zone v ∩ N v ⊆ used v
  S_eq : ∀ v, S v = ∑ ξ, (a v ξ : ℂ) •
    Transport.ptrace (used v) ((M v ξ)ᴴ * M v ξ * (g v * (g v)ᴴ))
  fresh : ∀ v, toCutPass.Fresh v (used v) {x₀ v} η
  squares : ∀ v, ∀ x ∈ zone v ∪ N v, sq x ∈ around v
  diam_cone : ∀ v, DiamLE (cone v) ρ

attribute [instance] DiskPass.fintype_Ξ

/-- The edges of the mesh that are tested in the second pass: both ends are good junctions. -/
abbrev Tested (exc : Finset (Vtx n)) := {e : Edg n // e.1 ∉ exc ∧ tip e ∉ exc}

namespace DiskPass
variable {sq : Site L → Vtx n} {δ Λ : ℝ} {c : ℕ} {η : ℝ} {ρ : ℕ} (D : DiskPass q sq δ Λ c η ρ)

/-- The free sites of the opened disks. The disks in `exc` are not opened. -/
def unused (exc : Finset (Vtx n)) : Finset (Site L) := excᶜ.biUnion fun v => D.N v \ D.used v

/-- The amplitude after the first pass. The good disks are replaced, with the choices `ξ`, and glued back.
The disks in `exc` are kept, with the cut. -/
def opened (exc : Finset (Vtx n)) (ξ : ∀ v, D.Ξ v) : Op (Site L) q :=
  (cprod excᶜ D.u)ᴴ * (D.RO * cprod exc D.Rin) * cprod excᶜ (fun v => D.M v (ξ v)) * cprod excᶜ D.g

end DiskPass

/-- **Second pass: the corridors**, for a set `exc` of exceptional junctions and a choice `ξ` of
replacements at the other junctions. The cuts are indexed by the tested edges.

* `A_eq`: the pass applies to the amplitude with opened disks.
* `separable`: the reference `S e` is a positive combination of products of positive operators on the two
  sides of the corridor.
* `fresh`: the inside of the corridor is inserted without temporary sites.
* `avoid_unused`, `avoid_exc`: the corridors do not touch the free sites of the opened disks and the cuts at
  the exceptional junctions.
* `components`: let the corridors in `good` be cut, and let `lab` be a labelling of the squares that is
  constant around the exceptional junctions and across the other tested edges. Then the outside amplitude,
  together with the insides of the other corridors, is a product over the labels. -/
structure CorridorPass {sq : Site L → Vtx n} {δ₁ Λ₁ : ℝ} {c₁ : ℕ} {η : ℝ} {ρ : ℕ}
    (D : DiskPass q sq δ₁ Λ₁ c₁ η ρ) (δ Λ : ℝ) (c : ℕ) (exc : Finset (Vtx n)) (ξ : ∀ v, D.Ξ v) extends
    CutPass (Site L) q (Tested exc) δ Λ c where
  A_eq : A = D.opened exc ξ
  separable : ∀ e, ∃ (k : ℕ) (a : Fin k → ℝ) (P₁ P₂ : Fin k → Op (Site L) q), (∀ j, 0 ≤ a j) ∧
    (∀ j, (P₁ j).PosSemidef ∧ SupportedOn {x ∈ zone e \ N e | sq x = side1 e.1} (P₁ j)) ∧
    (∀ j, (P₂ j).PosSemidef ∧ SupportedOn {x ∈ zone e \ N e | sq x = side2 e.1} (P₂ j)) ∧
    S e = ∑ j, (a j : ℂ) • (P₁ j * P₂ j)
  fresh : ∀ e, toCutPass.Fresh e ∅ ∅ η
  avoid_unused : ∀ e, Disjoint (cone e ∪ N e) (D.unused exc)
  avoid_exc : ∀ e, ∀ v ∈ exc, Disjoint (cone e ∪ N e) (D.zone v)
  components : ∀ (good : Finset (Tested exc)) (lab : Vtx n → Vtx n),
    (∀ v ∈ exc, ∀ Q ∈ around v, lab Q = lab v) → (∀ e ∉ good, lab (side1 e.1) = lab (side2 e.1)) →
    ∃ B : Vtx n → Op (Site L) q,
      (∀ Q, SupportedOn (univ.filter (fun x => lab (sq x) = Q) \ (good.biUnion N ∪ D.unused exc)) (B Q)) ∧
      RO * cprod goodᶜ Rin = cprod univ B
  squares : ∀ e, ∀ x ∈ zone e ∪ N e, sq x = side1 e.1 ∨ sq x = side2 e.1
  diam_cone : ∀ e, DiamLE (cone e) ρ

end Passes

/-! ### The resolution of one pass -/

namespace CutPass
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {I : Type*} [Fintype I] {δ Λ : ℝ} {c : ℕ}
  (P : CutPass V q I δ Λ c)

/-- The matrix `X` of the similarity. -/
def X : Op V q := frame P.u P.T P.RO P.Rin

/-- The operations of the cuts in `s` on the output, `(∏ u i)† ∏ T i`. -/
def outer (s : Finset I) : Op V q := (cprod s P.u)ᴴ * cprod s P.T

/-- The outside amplitude, the insides of the cuts in `s` and the operations of these cuts. -/
def core (s : Finset I) : Op V q := P.outer s * (P.RO * cprod s P.Rin)

/-- The region of the cut `i`. -/
def region (i : I) : Finset V := P.zone i ∪ P.N i

variable {P}

theorem disjoint_region (i j : I) (h : i ≠ j) : Disjoint (P.region i) (P.region j) := P.disjoint i j h

theorem zone_subset_region (i : I) : P.zone i ⊆ P.region i := subset_union_left

theorem N_subset_region (i : I) : P.N i ⊆ P.region i := subset_union_right

theorem disjoint_zone (i j : I) (h : i ≠ j) : Disjoint (P.zone i) (P.zone j) :=
  (P.disjoint i j h).mono subset_union_left subset_union_left

theorem disjoint_N (i j : I) (h : i ≠ j) : Disjoint (P.N i) (P.N j) :=
  (P.disjoint i j h).mono subset_union_right subset_union_right

theorem comm_u (i j : I) (h : i ≠ j) : Commute (P.u i) (P.u j) :=
  commute_of_supp disjoint_zone P.supp_u P.supp_u i j h

theorem comm_T (i j : I) (h : i ≠ j) : Commute (P.T i) (P.T j) :=
  commute_of_supp disjoint_zone P.supp_T P.supp_T i j h

theorem comm_Rin (i j : I) (h : i ≠ j) : Commute (P.Rin i) (P.Rin j) :=
  commute_of_supp disjoint_N P.supp_Rin P.supp_Rin i j h

theorem unitary_cprod_u (s : Finset I) : cprod s P.u ∈ unitary (Op V q) :=
  cprod_mem fun i _ => P.unitary_u i

theorem isUnit_X : IsUnit P.X := by
  refine (IsUnit.mul ?_ (isUnit_cprod fun i _ => P.isUnit_T i)).mul
    (P.isUnit_RO.mul (isUnit_cprod fun i _ => P.isUnit_Rin i))
  have h := unitary_cprod_u (P := P) univ
  exact ⟨⟨(cprod univ P.u)ᴴ, cprod univ P.u, Unitary.star_mul_self_of_mem h,
    Unitary.mul_star_self_of_mem h⟩, rfl⟩

theorem X_mul_inv : P.X * P.X⁻¹ = 1 :=
  mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp isUnit_X)

theorem inv_mul_X : P.X⁻¹ * P.X = 1 :=
  nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp isUnit_X)

/-- Proposition 10 for simultaneous cuts, `(∏ T i) R ∏ K i = R ∏ g i`. -/
theorem linked_cprod [DecidableEq I] (s : Finset I) :
    cprod s P.T * (P.RO * cprod univ P.Rin) * cprod s P.K = P.RO * cprod univ P.Rin * cprod s P.g := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hne : ∀ j ∈ s, i ≠ j := fun j hj e => hi (e ▸ hj)
    have cK := commute_of_supp disjoint_zone P.supp_K P.supp_K
    have cg := commute_of_supp disjoint_zone P.supp_g P.supp_g
    have c1 : Commute (P.K i) (cprod s P.K) := commute_cprod fun j hj => cK i j (hne j hj)
    have c2 : Commute (P.K i) (cprod s P.g) := commute_cprod fun j hj =>
      commute_of_supp disjoint_zone P.supp_K P.supp_g i j (hne j hj)
    rw [cprod_insert hi comm_T, cprod_insert hi cK, cprod_insert hi cg, c1.eq]
    calc P.T i * cprod s P.T * (P.RO * cprod univ P.Rin) * (cprod s P.K * P.K i)
        = P.T i * (cprod s P.T * (P.RO * cprod univ P.Rin) * cprod s P.K) * P.K i := by
          simp only [Matrix.mul_assoc]
      _ = P.T i * (P.RO * cprod univ P.Rin) * (cprod s P.g * P.K i) := by
          rw [ih]; simp only [Matrix.mul_assoc]
      _ = P.T i * (P.RO * cprod univ P.Rin) * P.K i * cprod s P.g := by
          rw [← c2.eq]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [P.linked i]; simp only [Matrix.mul_assoc]

/-- **Eq. (235)** for simultaneous cuts and an operator `Y₀` off the cuts. -/
theorem amp_conj {Y₀ : Op V q} (hY₀ : ∀ i, SupportedOn (P.zone i)ᶜ Y₀) :
    P.A * Y₀ * P.Aᴴ = P.X * (cprod univ (fun i => P.K i * (P.K i)ᴴ) * Y₀) * P.Xᴴ := by
  classical
  have hu := unitary_cprod_u (P := P) univ
  have hA : P.A = P.X * cprod univ P.K := by
    calc P.A = (cprod univ P.u)ᴴ * (cprod univ P.u * P.A) := by
          rw [← Matrix.mul_assoc, ← star_eq_conjTranspose, Unitary.star_mul_self_of_mem hu, Matrix.one_mul]
      _ = (cprod univ P.u)ᴴ * (cprod univ P.T * (P.RO * cprod univ P.Rin) * cprod univ P.K) := by
          rw [P.cut, linked_cprod]
      _ = _ := by simp only [X, frame, Matrix.mul_assoc]
  have cK := commute_of_supp disjoint_zone P.supp_K P.supp_K
  have hK' : ∀ i, SupportedOn (P.zone i) (P.K i)ᴴ := fun i => (P.supp_K i).conjTranspose
  have c1 : Commute Y₀ (cprod univ P.K)ᴴ := by
    rw [conjTranspose_cprod cK]
    exact commute_cprod fun i _ => (hY₀ i).commute (hK' i) disjoint_compl_left
  rw [cprod_mul cK (commute_of_supp disjoint_zone hK' hK') (commute_of_supp disjoint_zone P.supp_K hK'),
    ← conjTranspose_cprod cK, hA, conjTranspose_mul]
  calc P.X * cprod univ P.K * Y₀ * ((cprod univ P.K)ᴴ * P.Xᴴ)
      = P.X * (cprod univ P.K * (Y₀ * (cprod univ P.K)ᴴ)) * P.Xᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [c1.eq]; simp only [Matrix.mul_assoc]

/-- The references are positive definite. -/
theorem posDef_S (hδ : 0 ≤ δ) (i : I) : (P.S i).PosDef := by
  -- the multiplier is invertible
  have hR : IsUnit (P.RO * cprod univ P.Rin) := P.isUnit_RO.mul (isUnit_cprod fun i _ => P.isUnit_Rin i)
  have hK : IsUnit (P.K i) := by
    have h1 : IsUnit (P.T i * (P.RO * cprod univ P.Rin) * P.K i) := by
      rw [P.linked i]; exact hR.mul (P.isUnit_g i)
    exact isUnit_of_mul_isUnit_right h1
  have h1 : (P.K i * (P.K i)ᴴ).PosDef :=
    (posSemidef_self_mul_conjTranspose _).posDef_iff_isUnit.mpr (hK.mul hK.star)
  have h2 : (((1 + δ : ℝ) : ℂ) • P.S i).PosDef := by
    have := h1.add_posSemidef (Matrix.le_iff.mp (P.le_order i))
    rwa [add_sub_cancel] at this
  have h3 : (0 : ℝ) < 1 + δ := by linarith
  have h4 := h2.smul (Complex.zero_lt_real.mpr (inv_pos.mpr h3))
  rwa [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ h3.ne', Complex.ofReal_one, one_smul] at h4

theorem conj_mul_conj (B C : Op V q) : P.X * B * P.X⁻¹ * (P.X * C * P.X⁻¹) = P.X * (B * C) * P.X⁻¹ := by
  calc P.X * B * P.X⁻¹ * (P.X * C * P.X⁻¹) = P.X * B * (P.X⁻¹ * P.X) * C * P.X⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [inv_mul_X, Matrix.mul_one, Matrix.mul_assoc P.X]

/-- A change at the copies of the cut `i`, moved to the output by the similarity with `X`. -/
def push (P : CutPass V q I δ Λ c) (i : I) (F : Gate V q) (hF : F.supp = P.zone i) : Gate V q where
  supp := P.cone i
  op := P.X * F.op * P.X⁻¹
  inv := P.X * F.inv * P.X⁻¹
  supp_op := (P.transport i _ (hF ▸ F.supp_op)).1
  supp_inv := (P.transport i _ (hF ▸ F.supp_inv)).1
  op_inv := by rw [conj_mul_conj, F.op_inv, Matrix.mul_one, X_mul_inv]
  inv_op := by rw [conj_mul_conj, F.inv_op, Matrix.mul_one, X_mul_inv]

theorem size_push_le (i : I) (F : Gate V q) (hF : F.supp = P.zone i) :
    (P.push i F hF).size ≤ F.size * Real.exp Λ := by
  have key : ∀ B : Op V q, SupportedOn (P.zone i) B →
      ‖P.X * B * P.X⁻¹ - 1‖ ≤ Real.exp Λ * ‖B - 1‖ := fun B hB => by
    have h1 : P.X * B * P.X⁻¹ - 1 = P.X * (B - 1) * P.X⁻¹ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, X_mul_inv]
    rw [h1]
    exact (P.transport i _ (hB.sub (SupportedOn.one _))).2
  have h1 := key F.op (hF ▸ F.supp_op)
  have h2 := key F.inv (hF ▸ F.supp_inv)
  change ‖P.X * F.op * P.X⁻¹ - 1‖ + ‖P.X * F.inv * P.X⁻¹ - 1‖ ≤ (‖F.op - 1‖ + ‖F.inv - 1‖) * Real.exp Λ
  linarith

/-- The transported changes of all cuts together. -/
theorem cprod_push {F : I → Gate V q} (hF : ∀ i, (F i).supp = P.zone i) (s : Finset I) :
    cprod s (fun i => (P.push i (F i) (hF i)).op) * P.X = P.X * cprod s fun i => (F i).op := by
  have : ∀ l : List I, (l.map fun i => (P.push i (F i) (hF i)).op).prod * P.X =
      P.X * (l.map fun i => (F i).op).prod := fun l => by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, Matrix.mul_assoc, ih]
      change P.X * (F i).op * P.X⁻¹ * (P.X * _) = _
      calc P.X * (F i).op * P.X⁻¹ * (P.X * (l.map fun i => (F i).op).prod)
          = P.X * (F i).op * (P.X⁻¹ * P.X) * (l.map fun i => (F i).op).prod := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [inv_mul_X, Matrix.mul_one, Matrix.mul_assoc]
  exact this _

/-- **Consequence (P): the positive resolution of one pass**, Eqs. (235)-(238). For an operator `Y₀` off the
cuts, `A Y₀ A†` is a positive combination of the operators
`(∏ F i) X [∏_{i ∉ exc} S i ∏_{i ∈ exc} Y i Y₀] X† (∏ F i)†`. Here `F i` are commuting weak changes on the
cones, and the exceptional cuts `exc` form groups of diameter at most `d` at mutual distances larger than
`4 l + 4`. They carry positive operators `Y i`. The changes `F i` and the operators `Y i` do not depend
on `Y₀`. -/
theorem exists_resolution [NeZero q] [DecidableEq I] (P : CutPass V q I δ Λ c) {n : ℕ} [NeZero n]
    (pos : I → Vtx n) {κ : ℕ} (hκ : ∀ p, #{i | pos i = p} ≤ κ) {l d : ℕ} (hl : 2 ≤ l) {ζ : ℝ} (hζ0 : 0 < ζ)
    (hζ1 : ζ < 1 / 2) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / (10 ^ 6 * (κ + 1)) / l ^ 2)
    (hd : 24 * l * (1 + Real.log (1 / ζ)) ≤ d) :
    ∃ (m : ℕ) (w : Fin m → ℝ) (Y : Fin m → I → Op V q) (exc : Fin m → Finset I) (F : Fin m → I → Gate V q),
      (∀ j, 0 ≤ w j) ∧ (∀ j i, (Y j i).PosSemidef ∧ SupportedOn (P.zone i) (Y j i)) ∧
      (∀ j, Clustered pos (exc j) d (4 * l + 4)) ∧
      (∀ j i, (F j i).supp = P.cone i ∧ (F j i).size ≤ 2 * ζ * Real.exp Λ) ∧
      (∀ j i i', i ≠ i' → Commute (F j i).op (F j i').op) ∧
      ∀ Y₀ : Op V q, (∀ i, SupportedOn (P.zone i)ᶜ Y₀) → P.A * Y₀ * P.Aᴴ =
        ∑ j, (w j : ℂ) • (cprod univ (fun i => (F j i).op) *
          (P.X * (cprod (exc j)ᶜ P.S * cprod (exc j) (Y j) * Y₀) * P.Xᴴ) *
          (cprod univ fun i => (F j i).op)ᴴ) := by
  have hKK : ∀ i, SupportedOn (P.zone i) (P.K i * (P.K i)ᴴ) := fun i =>
    (P.supp_K i).mul (P.supp_K i).conjTranspose
  have hS : ∀ i, SupportedOn (P.zone i) (P.S i) := fun i => (P.supp_S i).mono sdiff_subset
  obtain ⟨m, w, Y, exc, hw, -, hY, hprod, hgood, hgr⟩ := positive_regrouping pos hκ hl hζ0 hζ1 hδ0 hδ
    (Z := P.zone) (S := P.S) (T := fun i => P.K i * (P.K i)ᴴ) (posDef_S hδ0) hS hKK P.order_le P.le_order
  choose F hF hFL using fun j =>
    pull_out_congruences (Z := P.zone) (S := P.S) (Y := Y j) (exc := exc j) hζ0.le hS (fun i => (hY j i).2)
      (hgood j)
  have hcF : ∀ j i i', i ≠ i' → Commute (F j i).op (F j i').op := fun j i i' h =>
    ((F j i).supp_op).commute (F j i').supp_op (by
      rw [(hF j i).1, (hF j i').1]; exact disjoint_zone i i' h)
  refine ⟨m, w, Y, exc, fun j i => P.push i (F j i) (hF j i).1, hw, hY, fun j => ?_, fun j i => ⟨rfl, ?_⟩,
    fun j i i' h => ?_, fun Y₀ hY₀ => ?_⟩
  · obtain ⟨g, hg⟩ := hgr j
    refine ⟨g, fun i hi i' hi' => ⟨fun h => ?_, (hg i hi i' hi').2⟩⟩
    exact_mod_cast ((hg i hi i' hi').1 h).trans hd
  · exact (size_push_le _ _ _).trans (mul_le_mul_of_nonneg_right (hF j i).2 (Real.exp_pos _).le)
  · have h1 := (hcF j i i' h).eq
    change P.X * (F j i).op * P.X⁻¹ * (P.X * (F j i').op * P.X⁻¹) =
      P.X * (F j i').op * P.X⁻¹ * (P.X * (F j i).op * P.X⁻¹)
    rw [conj_mul_conj, conj_mul_conj, h1]
  · rw [amp_conj hY₀, show cprod univ (fun i => P.K i * (P.K i)ᴴ) = ∑ j, (w j : ℂ) • cprod univ (Y j) from
      hprod _ (nodup_toList _), Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
    refine sum_congr rfl fun j _ => ?_
    have h1 := (hFL j (univ : Finset I).toList
      ((nodup_toList _).pairwise_of_forall_ne fun i _ i' _ h => disjoint_zone i i' h)).2
    have h2 : gprod ((univ : Finset I).toList.map (F j)) = cprod univ fun i => (F j i).op := by
      rw [gprod, List.map_map]; rfl
    have hZ : ∀ i, SupportedOn (P.zone i) (if i ∈ exc j then Y j i else P.S i) := fun i => by
      split_ifs; exacts [(hY j i).2, hS i]
    have h3 : cprod univ (fun i => if i ∈ exc j then Y j i else P.S i) =
        cprod (exc j)ᶜ P.S * cprod (exc j) (Y j) := by
      rw [cprod_univ_eq (exc j) (commute_of_supp (Z := P.zone) disjoint_zone hZ hZ)]
      congr 1
      · exact cprod_congr fun i hi => if_neg (by simpa using hi)
      · exact cprod_congr fun i hi => if_pos hi
    have h4 : cprod univ (Y j) = cprod univ (fun i => (F j i).op) *
        (cprod (exc j)ᶜ P.S * cprod (exc j) (Y j)) * (cprod univ fun i => (F j i).op)ᴴ := by
      rw [← h3, ← h2]; exact h1
    have h5 : Commute Y₀ (cprod univ fun i => (F j i).op)ᴴ := by
      rw [conjTranspose_cprod (hcF j)]
      exact commute_cprod fun i _ => (hY₀ i).commute
        ((hF j i).1 ▸ (F j i).supp_op.conjTranspose) disjoint_compl_left
    have h6 := cprod_push (P := P) (F := F j) (fun i => (hF j i).1) univ
    have h7 := congrArg conjTranspose h6
    rw [conjTranspose_mul, conjTranspose_mul] at h7
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, h4]
    congr 1
    generalize cprod univ (fun i => (F j i).op) = 𝔽 at *
    generalize cprod univ (fun i => (P.push i (F j i) (hF j i).1).op) = 𝔽' at *
    generalize cprod (exc j)ᶜ P.S * cprod (exc j) (Y j) = Z at *
    calc P.X * (𝔽 * Z * 𝔽ᴴ * Y₀) * P.Xᴴ = P.X * 𝔽 * Z * (𝔽ᴴ * Y₀) * P.Xᴴ := by
          simp only [Matrix.mul_assoc]
      _ = P.X * 𝔽 * Z * Y₀ * (𝔽ᴴ * P.Xᴴ) := by rw [← h5.eq]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [← h6, ← h7]; simp only [Matrix.mul_assoc]

/-! #### Good and exceptional cuts -/

theorem disjoint_biUnion_region {s t : Finset I} (h : Disjoint s t) :
    Disjoint (s.biUnion P.region) (t.biUnion P.region) :=
  (disjoint_biUnion_left _ _ _).mpr fun i hi => (disjoint_biUnion_right _ _ _).mpr fun j hj =>
    disjoint_region i j fun e => disjoint_left.mp h hi (e ▸ hj)

theorem supportedOn_outer (s : Finset I) : SupportedOn (s.biUnion P.zone) (P.outer s) :=
  (supportedOn_cprod fun i hi => (P.supp_u i).mono (subset_biUnion_of_mem P.zone hi)).conjTranspose.mul
    (supportedOn_cprod fun i hi => (P.supp_T i).mono (subset_biUnion_of_mem P.zone hi))

variable [DecidableEq I]

theorem X_eq (exc : Finset I) : P.X = P.outer excᶜ * P.core exc * cprod excᶜ P.Rin := by
  have hd : Disjoint (exc.biUnion P.region) (excᶜ.biUnion P.region) :=
    disjoint_biUnion_region disjoint_compl_right
  have h1 : SupportedOn (exc.biUnion P.region) (cprod exc P.u)ᴴ :=
    (supportedOn_cprod fun i hi => (P.supp_u i).mono ((zone_subset_region i).trans
      (subset_biUnion_of_mem P.region hi))).conjTranspose
  have h2 : SupportedOn (excᶜ.biUnion P.region) (P.outer excᶜ) :=
    (supportedOn_outer _).mono (biUnion_mono fun i _ => zone_subset_region i)
  have c1 := (h1.commute h2 hd).eq
  have c2 : Commute (cprod excᶜ P.Rin) (cprod exc P.Rin) := commute_cprod_cprod fun i hi j hj =>
    comm_Rin i j fun e => (mem_compl.mp hi) (e ▸ hj)
  rw [X, frame, cprod_univ_eq exc comm_u, cprod_univ_eq exc comm_T, cprod_univ_eq exc comm_Rin, c2.eq,
    conjTranspose_mul]
  rw [outer] at c1
  calc (cprod exc P.u)ᴴ * (cprod excᶜ P.u)ᴴ * (cprod excᶜ P.T * cprod exc P.T) *
        (P.RO * (cprod exc P.Rin * cprod excᶜ P.Rin))
      = (cprod exc P.u)ᴴ * ((cprod excᶜ P.u)ᴴ * cprod excᶜ P.T) * cprod exc P.T *
        (P.RO * cprod exc P.Rin * cprod excᶜ P.Rin) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [c1]; simp only [core, outer, Matrix.mul_assoc]

/-- The insides of good cuts are independent of everything else. -/
theorem X_conj (exc : Finset I) {Y : I → Op V q} (hY : ∀ i, SupportedOn (P.zone i) (Y i)) {Y₀ : Op V q}
    (hY₀ : ∀ i, SupportedOn (P.N i)ᶜ Y₀) :
    P.X * (cprod excᶜ P.S * cprod exc Y * Y₀) * P.Xᴴ =
      P.outer excᶜ * (P.core exc * (cprod excᶜ P.S * cprod exc Y * Y₀) * (P.core exc)ᴴ *
        cprod excᶜ fun i => P.Rin i * (P.Rin i)ᴴ) * (P.outer excᶜ)ᴴ := by
  have hR : ∀ i ∈ excᶜ, SupportedOn (excᶜ.biUnion P.N) (P.Rin i) := fun i hi =>
    (P.supp_Rin i).mono (subset_biUnion_of_mem P.N hi)
  have hoff : ∀ i ∈ exc, P.region i ⊆ (excᶜ.biUnion P.N)ᶜ := fun i hi =>
    subset_compl_iff_disjoint_right.mpr ((disjoint_biUnion_right _ _ _).mpr fun j hj =>
      (disjoint_region i j fun e => (mem_compl.mp hj) (e ▸ hi)).mono_right (N_subset_region j))
  have h1 : SupportedOn (excᶜ.biUnion P.N)ᶜ (cprod excᶜ P.S * cprod exc Y * Y₀) := by
    refine ((supportedOn_cprod fun i hi => (P.supp_S i).mono ?_).mul (supportedOn_cprod fun i hi =>
      (hY i).mono ((zone_subset_region i).trans (hoff i hi)))).mul
      (supportedOn_compl_biUnion fun i _ => hY₀ i)
    refine subset_compl_iff_disjoint_right.mpr ((disjoint_biUnion_right _ _ _).mpr fun j _ => ?_)
    rcases eq_or_ne i j with rfl | hij
    · exact sdiff_disjoint
    · exact (P.disjoint i j hij).mono (sdiff_subset.trans subset_union_left) subset_union_right
  have h2 : SupportedOn (excᶜ.biUnion P.N)ᶜ (P.core exc) :=
    ((supportedOn_outer exc).mono (biUnion_subset.mpr fun i hi =>
      (zone_subset_region i).trans (hoff i hi))).mul
      ((supportedOn_compl_biUnion fun i _ => P.supp_RO i).mul
        (supportedOn_cprod fun i hi => (P.supp_Rin i).mono ((N_subset_region i).trans (hoff i hi))))
  have hRR := supportedOn_cprod hR
  have h3 : cprod excᶜ (fun i => P.Rin i * (P.Rin i)ᴴ) = cprod excᶜ P.Rin * (cprod excᶜ P.Rin)ᴴ := by
    have hs : ∀ i, SupportedOn (P.N i) (P.Rin i)ᴴ := fun i => (P.supp_Rin i).conjTranspose
    rw [cprod_mul comm_Rin (commute_of_supp disjoint_N hs hs) (commute_of_supp disjoint_N P.supp_Rin hs),
      conjTranspose_cprod comm_Rin]
  have c1 := hRR.mul_comm h1 disjoint_compl_right
  have c2 := (hRR.mul hRR.conjTranspose).mul_comm h2.conjTranspose disjoint_compl_right
  rw [h3, X_eq exc, conjTranspose_mul, conjTranspose_mul]
  generalize cprod excᶜ P.S * cprod exc Y * Y₀ = Z at *
  generalize cprod excᶜ P.Rin = Q at *
  calc P.outer excᶜ * P.core exc * Q * Z * (Qᴴ * ((P.core exc)ᴴ * (P.outer excᶜ)ᴴ))
      = P.outer excᶜ * P.core exc * (Q * Z) * Qᴴ * (P.core exc)ᴴ * (P.outer excᶜ)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = P.outer excᶜ * P.core exc * Z * (Q * Qᴴ * (P.core exc)ᴴ) * (P.outer excᶜ)ᴴ := by
        rw [c1]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [c2]; simp only [Matrix.mul_assoc]

end CutPass

/-! ### One row of insertions -/

section Steps
variable {L : ℕ} [NeZero L] {q : ℕ} [NeZero q] {I : Type*} [Fintype I] {δ Λ : ℝ} {c : ℕ}
  {a : Word (Site L) q} {k ρ : ℕ} {η η' : ℝ} {X : Op (Site L) q}

/-- **One row of insertions, steps (f).** The good cuts in `s` receive their insides. The free sites are
`F'` and the free sites `N i \ G i` of these cuts. The operation takes three layers. -/
theorem CutPass.insert {P : CutPass (Site L) q I δ Λ c} (s : Finset I)
    {G R : I → Finset (Site L)} (hfresh : ∀ i, P.Fresh i (G i) (R i) η) (hη : 6 * η ≤ η')
    (hdiam : ∀ i, DiamLE (P.region i) ρ) {F' : Finset (Site L)} (hF' : ∀ i ∈ s, Disjoint (P.region i) F')
    (hX : Prepared k ρ η' (F' ∪ s.biUnion fun i => P.N i \ G i) ∅ a X) :
    Prepared (k + 3) ρ η' F' (s.biUnion R) a (P.outer s * (Transport.ptrace (s.biUnion G) X *
      cprod s fun i => P.Rin i * (P.Rin i)ᴴ) * (P.outer s)ᴴ) := by
  choose t m H ε ht hm hI using hfresh
  have hON : ∀ i, P.zone i \ P.N i ∪ P.N i = P.region i := fun i => sdiff_union_self_eq_union
  have hd : s.toList.Pairwise fun i j =>
      Disjoint (P.zone i \ P.N i ∪ P.N i) (P.zone j \ P.N j ∪ P.N j) :=
    (nodup_toList _).pairwise_of_forall_ne fun i _ j _ hij => by
      rw [hON, hON]; exact CutPass.disjoint_region i j hij
  obtain ⟨n, p, b, w, hp, -, hg, hl, h⟩ := exists_insertion_row s.toList (nodup_toList _)
    (fun i _ => hI i) hd a
  have h1 := h X (by
    rw [suppUnion_toList]
    exact hX.supportedOn.mono (compl_subset_compl.mpr subset_union_right))
  simp only [suppUnion_toList] at h1
  -- the scalars
  have h2 : cprod s (fun i => P.Rin i * (P.Rin i)ᴴ) = ((∏ i ∈ s, t i : ℝ) : ℂ) • (s.toList.map m).prod := by
    rw [cprod_congr fun i _ => hm i, cprod_smul _ (commute_of_supp CutPass.disjoint_N
      (fun i => (hI i).supp_m) fun i => (hI i).supp_m), Complex.ofReal_prod]
    rfl
  have hR : ∀ i, R i ⊆ P.N i \ G i := fun i => (hI i).mixed
  have hreg : ∀ i, P.N i \ G i ⊆ P.region i := fun i => sdiff_subset.trans (CutPass.N_subset_region i)
  -- the input of the row
  have h3 : Prepared k ρ η' F' (s.biUnion R) a
      (X * Insertion.blank (s.biUnion fun i => (P.N i \ G i) \ R i) a) := by
    have := hX.mul_blank (F' := F') (B := s.biUnion fun i => (P.N i \ G i) \ R i) (M := s.biUnion R) ?_ ?_
    · rwa [empty_union] at this
    · congr 1
      ext x
      simp only [mem_biUnion, mem_union, mem_sdiff]
      constructor
      · rintro ⟨i, hi, hx⟩
        by_cases hxR : x ∈ R i
        exacts [Or.inr ⟨i, hi, hxR⟩, Or.inl ⟨i, hi, hx, hxR⟩]
      · rintro (⟨i, hi, hx, -⟩ | ⟨i, hi, hx⟩)
        exacts [⟨i, hi, hx⟩, ⟨i, hi, mem_sdiff.mp (hR i hx)⟩]
    · rw [empty_union, disjoint_biUnion_left]
      refine fun i hi => disjoint_union_right.mpr ⟨(hF' i hi).mono_left (sdiff_subset.trans (hreg i)),
        (disjoint_biUnion_right _ _ _).mpr fun j hj => ?_⟩
      rcases eq_or_ne i j with rfl | hij
      · exact sdiff_disjoint
      · exact (CutPass.disjoint_region i j hij).mono (sdiff_subset.trans (hreg i)) ((hR j).trans (hreg j))
  have hq : (0 : ℝ) ≤ ((q : ℝ) ^ #(s.biUnion R))⁻¹ := by positivity
  have hprod : 0 ≤ ∏ i ∈ s, t i := prod_nonneg fun i _ => ht i
  -- one branch of the row
  have h4 : ∀ e, Prepared (k + 3) ρ η' F' (s.biUnion R) a ((cprod s fun i => (P.u i)ᴴ) *
      (gprod (s.toList.map (b e)) * (gprod (s.toList.map (w e)) *
        (X * Insertion.blank (s.biUnion fun i => (P.N i \ G i) \ R i) a) *
        (gprod (s.toList.map (w e)))ᴴ) * (gprod (s.toList.map (b e)))ᴴ) *
      (cprod s fun i => (P.u i)ᴴ)ᴴ) := fun e => by
    refine ((h3.layer (hl e).2 fun g hg' => ?_).layer (hl e).1 fun g hg' => ?_).unitaries
      CutPass.disjoint_zone (fun i => (P.supp_u i).conjTranspose) (fun i => Unitary.star_mem (P.unitary_u i))
      (fun i _ => GateCalculus.diamLE_mono (hdiam i) (CutPass.zone_subset_region i) le_rfl)
      fun i hi => (hF' i hi).mono_left (CutPass.zone_subset_region i)
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg'
      obtain ⟨-, hs, hu, -⟩ := hg e i hi
      rw [hs, hON]
      exact ⟨hdiam i, Or.inl hu, hF' i (mem_toList.mp hi)⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg'
      obtain ⟨hs, -, -, hu⟩ := hg e i hi
      rw [hs, hON]
      exact ⟨hdiam i, Or.inr (hu.trans hη), hF' i (mem_toList.mp hi)⟩
  have h5 := Prepared.sum (p := fun e => (∏ i ∈ s, t i) * (p e * ((q : ℝ) ^ #(s.biUnion R))⁻¹))
    (fun e => mul_nonneg hprod (mul_nonneg (hp e) hq)) h4
  convert h5 using 1
  have h6 : (cprod s fun i => (P.u i)ᴴ) = (cprod s P.u)ᴴ := (conjTranspose_cprod CutPass.comm_u).symm
  rw [CutPass.outer, h2, h6, conjTranspose_mul, conjTranspose_conjTranspose]
  calc (cprod s P.u)ᴴ * cprod s P.T * (Transport.ptrace (s.biUnion G) X *
        ((∏ i ∈ s, t i : ℝ) : ℂ) • (s.toList.map m).prod) * ((cprod s P.T)ᴴ * cprod s P.u)
      = ((∏ i ∈ s, t i : ℝ) : ℂ) • ((cprod s P.u)ᴴ * ((s.toList.map P.T).prod *
          (Transport.ptrace (s.biUnion G) X * (s.toList.map m).prod) * ((s.toList.map P.T).prod)ᴴ) *
          cprod s P.u) := by
        simp only [cprod, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = _ := by
        rw [h1, Matrix.mul_sum, Matrix.sum_mul, smul_sum]
        refine sum_congr rfl fun e _ => ?_
        simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, conjTranspose_mul, Matrix.mul_assoc]
        congr 1
        push_cast
        ring

end Steps

/-! ### The second pass -/

section Second
variable {L : ℕ} [NeZero L] {q : ℕ} [NeZero q] {n : ℕ} [NeZero n] {sq : Site L → Vtx n} {δ₁ Λ₁ : ℝ}
  {c₁ : ℕ} {η : ℝ} {ρ : ℕ} {D : DiskPass q sq δ₁ Λ₁ c₁ η ρ} {δ₂ Λ₂ : ℝ} {c₂ : ℕ} {exc : Finset (Vtx n)}
  {ξ : ∀ v, D.Ξ v}

/-- **Sources, steps (d) and (e).** Let `exc₂` be the exceptional corridors, and let `lab` be a labelling
of the squares that is constant around the exceptional junctions and across the exceptional corridors, with
level sets of diameter at most `ρ`. Then the source of the second pass, together with the operations at all
exceptional places, is prepared by one layer of unitary gates. -/
theorem CorridorPass.source (C : CorridorPass D δ₂ Λ₂ c₂ exc ξ) (hδ₂ : 0 ≤ δ₂) (hn : 2 ≤ n)
    {exc₂ : Finset (Tested exc)} {lab : Vtx n → Vtx n} (hlab₁ : ∀ v ∈ exc, ∀ Q ∈ around v, lab Q = lab v)
    (hlab₂ : ∀ e ∈ exc₂, lab (side1 e.1) = lab (side2 e.1))
    (hdiam : ∀ x y, lab (sq x) = lab (sq y) → Site.dist x y ≤ ρ) {Y : Vtx n → Op (Site L) q}
    (hY : ∀ v, (Y v).PosSemidef ∧ SupportedOn (D.zone v) (Y v)) {Y' : Tested exc → Op (Site L) q}
    (hY' : ∀ e, (Y' e).PosSemidef ∧ SupportedOn (C.zone e) (Y' e)) (a : Word (Site L) q) (η' : ℝ) :
    Prepared 1 ρ η' (D.unused exc ∪ exc₂ᶜ.biUnion C.N) ∅ a (D.outer exc * C.core exc₂ *
      (cprod exc₂ᶜ C.S * cprod exc₂ Y' * cprod exc Y) * (D.outer exc * C.core exc₂)ᴴ) := by
  classical
  -- the parts of the source
  set free := exc₂ᶜ.biUnion C.N ∪ D.unused exc with hfree
  let Dc : Vtx n → Finset (Site L) := fun Q => univ.filter (fun x => lab (sq x) = Q) \ free
  have hmem : ∀ {x Q}, x ∈ Dc Q ↔ lab (sq x) = Q ∧ x ∉ free := fun {x Q} => by
    simp only [Dc, mem_sdiff, mem_filter, mem_univ, true_and]
  have hD : ∀ Q Q', Q ≠ Q' → Disjoint (Dc Q) (Dc Q') := fun Q Q' h => disjoint_left.mpr fun x hx hx' =>
    h ((hmem.mp hx).1.symm.trans (hmem.mp hx').1)
  have hDr : ∀ Q, DiamLE (Dc Q) ρ := fun Q x hx y hy =>
    hdiam x y ((hmem.mp hx).1.trans (hmem.mp hy).1.symm)
  have hU : (univ.biUnion Dc)ᶜ = D.unused exc ∪ exc₂ᶜ.biUnion C.N := by
    ext x
    rw [union_comm, ← hfree, mem_compl, mem_biUnion]
    constructor
    · intro h
      by_contra hx
      exact h ⟨lab (sq x), mem_univ _, hmem.mpr ⟨rfl, hx⟩⟩
    · rintro hx ⟨Q, -, h⟩
      exact (hmem.mp h).2 hx
  -- the regions of the exceptional places lie in one part each
  have hfreeN : ∀ {x} {e : Tested exc}, x ∈ C.region e → x ∉ C.N e ∨ e ∈ exc₂ → x ∉ free := by
    intro x e hx he h
    rcases mem_union.mp h with h | h
    · obtain ⟨e', he', hx'⟩ := mem_biUnion.mp h
      rcases eq_or_ne e e' with rfl | hee
      · exact he.elim (fun h => h hx') fun h => mem_compl.mp he' h
      · exact disjoint_left.mp (CutPass.disjoint_region e e' hee) hx (CutPass.N_subset_region _ hx')
    · exact disjoint_left.mp (C.avoid_unused e)
        (union_subset_union_left (C.zone_subset e) hx) h
  have hzone₂ : ∀ e ∈ exc₂, C.zone e ⊆ Dc (lab (side1 e.1)) := fun e he x hx => by
    have hx' := CutPass.zone_subset_region (P := C.toCutPass) e hx
    refine hmem.mpr ⟨?_, hfreeN hx' (Or.inr he)⟩
    rcases C.squares e x hx' with h | h
    · rw [h]
    · rw [h, hlab₂ e he]
  have hzone₁ : ∀ v ∈ exc, D.zone v ⊆ Dc (lab v) := fun v hv x hx => by
    refine hmem.mpr ⟨hlab₁ v hv _ (D.squares v x (mem_union_left _ hx)), fun h => ?_⟩
    rcases mem_union.mp h with h | h
    · obtain ⟨e, -, hx'⟩ := mem_biUnion.mp h
      exact disjoint_left.mp (C.avoid_exc e v hv) (mem_union_right _ hx') hx
    · obtain ⟨v', hv', hx'⟩ := mem_biUnion.mp h
      have hne : v ≠ v' := fun e => mem_compl.mp hv' (e ▸ hv)
      exact disjoint_left.mp (D.disjoint v v' hne) (mem_union_left _ hx)
        (mem_union_right _ (mem_sdiff.mp hx').1)
  obtain ⟨B, hB, hBeq⟩ := C.components exc₂ᶜ lab hlab₁ fun e he => hlab₂ e (by simpa using he)
  rw [compl_compl] at hBeq
  -- the operations and the outside amplitude split over the parts
  have hparts : Parts Dc (D.outer exc * C.core exc₂) := by
    refine .mul hD (.mul hD ?_ (.cprod hD fun v hv => .of_supportedOn ((D.supp_T v).mono (hzone₁ v hv))))
      (.mul hD (.mul hD ?_ (.cprod hD fun e he => .of_supportedOn ((C.supp_T e).mono (hzone₂ e he)))) ?_)
    · rw [conjTranspose_cprod CutPass.comm_u]
      exact .cprod hD fun v hv => .of_supportedOn ((D.supp_u v).conjTranspose.mono (hzone₁ v hv))
    · rw [conjTranspose_cprod CutPass.comm_u]
      exact .cprod hD fun e he => .of_supportedOn ((C.supp_u e).conjTranspose.mono (hzone₂ e he))
    · exact ⟨B, hB, hBeq⟩
  -- the references are sums of products over the two sides
  choose kk aa P₁ P₂ haa hP₁ hP₂ hS using C.separable
  have hne : ∀ e, Nonempty (Fin (kk e)) := fun e => nonempty_of_posDef (CutPass.posDef_S hδ₂ e) (hS e)
  have hQs : ∀ e j, SupportedOn (C.zone e \ C.N e) (P₁ e j * P₂ e j) := fun e j =>
    ((hP₁ e j).2.mono (filter_subset _ _)).mul ((hP₂ e j).2.mono (filter_subset _ _))
  have hdis : ∀ e e', e ≠ e' → Disjoint (C.zone e \ C.N e) (C.zone e' \ C.N e') := fun e e' h =>
    (CutPass.disjoint_zone e e' h).mono sdiff_subset sdiff_subset
  obtain ⟨E, _, c, χ, hc, hexp⟩ := exists_expansion (Ξ := fun e => Fin (kk e)) (fun e => (hne e).some) haa
    (Q := fun e j => P₁ e j * P₂ e j) hdis hQs exc₂ᶜ
  have hS' : cprod exc₂ᶜ C.S = ∑ x, (c x : ℂ) • cprod exc₂ᶜ fun e => P₁ e (χ x e) * P₂ e (χ x e) := by
    rw [← hexp]
    exact cprod_congr fun e _ => hS e
  rw [hS', Matrix.sum_mul, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  simp only [Matrix.smul_mul, Matrix.mul_smul]
  refine Prepared.sum hc fun x => ?_
  have hpos₁ : PosParts Dc (exc₂ᶜ.biUnion fun e => C.zone e \ C.N e)
      (cprod exc₂ᶜ fun e => P₁ e (χ x e) * P₂ e (χ x e)) := by
    refine .cprod hD hdis (fun e => hQs e _) fun e _ => ?_
    have hside : ∀ R : Vtx n, {y ∈ C.zone e \ C.N e | sq y = R} ⊆
        Dc (lab R) ∩ {y ∈ C.zone e \ C.N e | sq y = R} := fun R y hy => by
      refine mem_inter.mpr ⟨hmem.mpr ⟨by rw [(mem_filter.mp hy).2], ?_⟩, hy⟩
      obtain ⟨hy1, hy2⟩ := mem_sdiff.mp (mem_filter.mp hy).1
      exact hfreeN (CutPass.zone_subset_region _ hy1) (Or.inl hy2)
    refine (PosParts.mul hD ?_ (.of_supportedOn (hP₁ e _).1 ((hP₁ e _).2.mono (hside _)))
      (.of_supportedOn (hP₂ e _).1 ((hP₂ e _).2.mono (hside _)))).mono
      (union_subset (filter_subset _ _) (filter_subset _ _))
    refine disjoint_left.mpr fun y hy hy' => side2_ne_side1 hn e.1 ?_
    exact (mem_filter.mp hy').2.symm.trans (mem_filter.mp hy).2
  have hpos₂ : PosParts Dc (exc₂.biUnion C.zone) (cprod exc₂ Y') :=
    .cprod hD CutPass.disjoint_zone (fun e => (hY' e).2) fun e he => .of_supportedOn (hY' e).1
      ((hY' e).2.mono (subset_inter (hzone₂ e he) Subset.rfl))
  have hpos₃ : PosParts Dc (exc.biUnion D.zone) (cprod exc Y) :=
    .cprod hD CutPass.disjoint_zone (fun v => (hY v).2) fun v hv => .of_supportedOn (hY v).1
      ((hY v).2.mono (subset_inter (hzone₁ v hv) Subset.rfl))
  rw [← hU]
  refine .of_posParts hD hDr (.conj hD (.mul hD ?_ (.mul hD ?_ hpos₁ hpos₂) hpos₃) hparts)
  · refine disjoint_union_left.mpr ⟨?_, ?_⟩ <;>
    · refine (disjoint_biUnion_left _ _ _).mpr fun e _ => (disjoint_biUnion_right _ _ _).mpr fun v hv => ?_
      refine (C.avoid_exc e v hv).mono_left (Subset.trans ?_ subset_union_left)
      first
      | exact C.zone_subset e
      | exact sdiff_subset.trans (C.zone_subset e)
  · refine (disjoint_biUnion_left _ _ _).mpr fun e he => (disjoint_biUnion_right _ _ _).mpr fun e' he' => ?_
    exact (CutPass.disjoint_zone e e' fun h => mem_compl.mp he (h ▸ he')).mono_left sdiff_subset

/-- **The second pass, steps (c)-(f).** Let `exc` be an exceptional set of the first pass with positive
operators `Y v`. The amplitude with opened disks, the operators `Y v` at the input and the operations of the
exceptional disks at the output give an operator that is prepared by `c₂ + 4` layers. The free sites of the
opened disks are not touched. -/
theorem CorridorPass.prepared (C : CorridorPass D δ₂ Λ₂ c₂ exc ξ) {r d₁ d₂ w₁ l₂ : ℕ} {ζ₂ η' : ℝ}
    (hsq : ∀ x y, Site.dist x y ≤ (supDist (sq x) (sq y) + 1) * r) (hρ : (2 * d₁ + d₂ + 7) * r ≤ ρ)
    (hn : 2 ≤ n) (hexc : Clustered id exc d₁ w₁) (hw₁ : 2 ≤ w₁) (hl₂ : 2 ≤ l₂) (hζ0 : 0 < ζ₂)
    (hζ1 : ζ₂ < 1 / 2) (hδ0 : 0 ≤ δ₂) (hδ : δ₂ ≤ 1 / (3 * 10 ^ 6) / l₂ ^ 2)
    (hd₂ : 24 * l₂ * (1 + Real.log (1 / ζ₂)) ≤ d₂) (hsep : d₁ ≤ 4 * l₂) (hη : 6 * η ≤ η')
    (hη₂ : 2 * ζ₂ * Real.exp Λ₂ ≤ η') {Y : Vtx n → Op (Site L) q}
    (hY : ∀ v, (Y v).PosSemidef ∧ SupportedOn (D.zone v) (Y v)) (a : Word (Site L) q) :
    Prepared (c₂ + 4) ρ η' (D.unused exc) ∅ a
      (D.outer exc * (D.opened exc ξ * cprod exc Y * (D.opened exc ξ)ᴴ) * (D.outer exc)ᴴ) := by
  classical
  have hκ : ∀ p : Vtx n, #{e : Tested exc | e.1.1 = p} ≤ 2 := fun p => by
    refine (card_le_card_of_injOn (t := (univ : Finset Bool)) (fun e => e.1.2) (fun _ _ => mem_univ _)
      fun e he e' he' h => ?_).trans (by simp)
    have h1 : e.1.1 = p := by simpa using he
    have h2 : e'.1.1 = p := by simpa using he'
    exact Subtype.ext (Prod.ext (h1.trans h2.symm) h)
  obtain ⟨m, w, Y', exc₂, F, hw, hY', hcl, hF, hcF, hres⟩ := C.toCutPass.exists_resolution
    (pos := fun e => e.1.1) hκ hl₂ hζ0 hζ1 hδ0 (hδ.trans_eq (by norm_num)) hd₂
  -- the operations at the exceptional disks commute with the second pass
  have hoffz : ∀ e, Disjoint (C.cone e ∪ C.N e) (exc.biUnion D.zone) := fun e =>
    (disjoint_biUnion_right _ _ _).mpr fun v hv => C.avoid_exc e v hv
  have hW := CutPass.supportedOn_outer (P := D.toCutPass) exc
  have hY₀ : SupportedOn (exc.biUnion D.zone) (cprod exc Y) :=
    supportedOn_cprod fun v hv => (hY v).2.mono (subset_biUnion_of_mem D.zone hv)
  have hoff : ∀ {e} {Z : Finset (Site L)} {B : Op (Site L) q}, Z ⊆ C.cone e ∪ C.N e →
      SupportedOn (exc.biUnion D.zone) B → SupportedOn Zᶜ B := fun {e Z B} hZ hB =>
    hB.compl_of_disjoint ((hoffz e).symm.mono_right hZ)
  have hregion : ∀ e, C.region e ⊆ C.cone e ∪ C.N e := fun e =>
    union_subset_union_left (C.zone_subset e)
  rw [← C.A_eq, hres _ fun e => hoff ((C.zone_subset e).trans subset_union_left) hY₀, Matrix.mul_sum,
    Matrix.sum_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul]
  refine Prepared.sum hw fun j => ?_
  -- the weak changes of this pass
  have c1 : Commute (D.outer exc) (cprod univ fun e => (F j e).op) := commute_cprod fun e _ =>
    hW.commute (F j e).supp_op (by rw [(hF j e).1]; exact (hoffz e).symm.mono_right subset_union_left)
  have h1 : D.outer exc * (cprod univ (fun e => (F j e).op) * (C.X * (cprod (exc₂ j)ᶜ C.S *
        cprod (exc₂ j) (Y' j) * cprod exc Y) * C.Xᴴ) * (cprod univ fun e => (F j e).op)ᴴ) * (D.outer exc)ᴴ =
      cprod univ (fun e => (F j e).op) * (D.outer exc * (C.X * (cprod (exc₂ j)ᶜ C.S *
        cprod (exc₂ j) (Y' j) * cprod exc Y) * C.Xᴴ) * (D.outer exc)ᴴ) *
        (cprod univ fun e => (F j e).op)ᴴ := by
    have c2 := congrArg conjTranspose c1.eq
    rw [conjTranspose_mul, conjTranspose_mul] at c2
    generalize cprod univ (fun e => (F j e).op) = 𝔽 at *
    generalize C.X * _ * C.Xᴴ = Z
    calc D.outer exc * (𝔽 * Z * 𝔽ᴴ) * (D.outer exc)ᴴ = (D.outer exc * 𝔽) * Z * (𝔽ᴴ * (D.outer exc)ᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [c1.eq, c2]; simp only [Matrix.mul_assoc]
  rw [h1]
  refine Prepared.colored (color := C.color) (hcF j) (fun e e' h h' => ?_) (fun e => ⟨?_, ?_, ?_⟩) ?_
  · rw [(hF j e).1, (hF j e').1]; exact C.cone_disjoint e e' h h'
  · rw [(hF j e).1]; exact C.diam_cone e
  · exact (hF j e).2.trans hη₂
  · rw [(hF j e).1]; exact (C.avoid_unused e).mono_left subset_union_left
  -- the good corridors
  rw [CutPass.X_conj (exc₂ j) (fun e => (hY' j e).2) fun e => hoff subset_union_right hY₀]
  have h2 : D.outer exc * (C.outer (exc₂ j)ᶜ * (C.core (exc₂ j) * (cprod (exc₂ j)ᶜ C.S *
        cprod (exc₂ j) (Y' j) * cprod exc Y) * (C.core (exc₂ j))ᴴ *
        cprod (exc₂ j)ᶜ fun e => C.Rin e * (C.Rin e)ᴴ) * (C.outer (exc₂ j)ᶜ)ᴴ) * (D.outer exc)ᴴ =
      C.outer (exc₂ j)ᶜ * (Transport.ptrace ((exc₂ j)ᶜ.biUnion fun _ => ∅) (D.outer exc * C.core (exc₂ j) *
        (cprod (exc₂ j)ᶜ C.S * cprod (exc₂ j) (Y' j) * cprod exc Y) *
        (D.outer exc * C.core (exc₂ j))ᴴ) *
        cprod (exc₂ j)ᶜ fun e => C.Rin e * (C.Rin e)ᴴ) * (C.outer (exc₂ j)ᶜ)ᴴ := by
    have h3 : (exc₂ j)ᶜ.biUnion (fun _ => (∅ : Finset (Site L))) = ∅ := by ext x; simp
    have h4 : ∀ B : Op (Site L) q, Transport.ptrace ∅ B = B := fun B => by
      rw [Transport.ptrace_apply, card_empty, pow_zero, one_smul,
        expect_eq_self (by rw [compl_empty]; exact SupportedOn.univ B)]
    have hall : Disjoint (exc.biUnion D.zone) ((exc₂ j)ᶜ.biUnion fun e => C.cone e ∪ C.N e) :=
      (disjoint_biUnion_right _ _ _).mpr fun e _ => (hoffz e).symm
    have c3 := (hW.commute ((CutPass.supportedOn_outer (P := C.toCutPass) (exc₂ j)ᶜ).mono (biUnion_mono
      fun e _ => (C.zone_subset e).trans subset_union_left)) hall).eq
    have hRR : SupportedOn ((exc₂ j)ᶜ.biUnion fun e => C.cone e ∪ C.N e)
        (cprod (exc₂ j)ᶜ fun e => C.Rin e * (C.Rin e)ᴴ) := supportedOn_cprod fun e he =>
      ((C.supp_Rin e).mul (C.supp_Rin e).conjTranspose).mono (subset_union_right.trans
        (subset_biUnion_of_mem (fun e => C.cone e ∪ C.N e) he))
    have c4 := (hW.conjTranspose.commute hRR hall).eq
    have c5 := congrArg conjTranspose c3
    rw [conjTranspose_mul, conjTranspose_mul] at c5
    rw [h3, h4, conjTranspose_mul (D.outer exc)]
    generalize cprod (exc₂ j)ᶜ (fun e => C.Rin e * (C.Rin e)ᴴ) = Q at *
    generalize cprod (exc₂ j)ᶜ C.S * cprod (exc₂ j) (Y' j) * cprod exc Y = Z at *
    calc D.outer exc * (C.outer (exc₂ j)ᶜ * (C.core (exc₂ j) * Z * (C.core (exc₂ j))ᴴ * Q) *
          (C.outer (exc₂ j)ᶜ)ᴴ) * (D.outer exc)ᴴ
        = (D.outer exc * C.outer (exc₂ j)ᶜ) * C.core (exc₂ j) * Z * (C.core (exc₂ j))ᴴ * Q *
          ((C.outer (exc₂ j)ᶜ)ᴴ * (D.outer exc)ᴴ) := by simp only [Matrix.mul_assoc]
      _ = C.outer (exc₂ j)ᶜ * D.outer exc * C.core (exc₂ j) * Z * (C.core (exc₂ j))ᴴ *
          (Q * (D.outer exc)ᴴ) * (C.outer (exc₂ j)ᶜ)ᴴ := by
          rw [c3, c5]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [← c4]; simp only [Matrix.mul_assoc]
  rw [h2]
  have hr3 : 3 * r ≤ ρ := (Nat.mul_le_mul_right r (by omega)).trans hρ
  have h5 := CutPass.insert (P := C.toCutPass) (k := 1) (ρ := ρ) (a := a) (exc₂ j)ᶜ (G := fun _ => ∅)
    (R := fun _ => ∅) C.fresh hη (fun e => diamLE_of_around (v := e.1.1) hsq hr3 fun x hx => ?_)
    (F' := D.unused exc) (fun e _ => (C.avoid_unused e).mono_left (hregion e)) (X := D.outer exc *
      C.core (exc₂ j) * (cprod (exc₂ j)ᶜ C.S * cprod (exc₂ j) (Y' j) * cprod exc Y) *
      (D.outer exc * C.core (exc₂ j))ᴴ) ?_
  · have h6 : (exc₂ j)ᶜ.biUnion (fun _ => (∅ : Finset (Site L))) = ∅ := by ext x; simp
    rw [h6] at h5 ⊢
    exact h5
  · rcases C.squares e x hx with h | h
    · rw [h]; exact side1_mem_around _
    · rw [h]; exact side2_mem_around _
  -- the source
  obtain ⟨lab, hlab₁, hlab₂, hlab⟩ := exists_labels (fun e : Tested exc => e.1) hexc hw₁ (hcl j)
    (by omega)
  have h7 := C.source hδ0 hn hlab₁ hlab₂ (fun x y h => ((hsq x y).trans (Nat.mul_le_mul_right r
    (Nat.add_le_add_right (hlab _ _ h) 1))).trans hρ) hY (hY' j) a η'
  simpa only [sdiff_empty] using h7

end Second

/-! ### The first pass and the conclusion -/

section First
variable {L : ℕ} [NeZero L] {q : ℕ} {n : ℕ} [NeZero n] {sq : Site L → Vtx n} {δ₁ Λ₁ : ℝ} {c₁ : ℕ} {η : ℝ}
  {ρ : ℕ} {D : DiskPass q sq δ₁ Λ₁ c₁ η ρ}

theorem DiskPass.used_subset (v : Vtx n) : D.used v ⊆ D.N v := by
  obtain ⟨t, m, H, ε, -, -, h⟩ := D.fresh v
  exact h.temporary

theorem DiskPass.x₀_mem (v : Vtx n) : D.x₀ v ∈ D.N v \ D.used v := by
  obtain ⟨t, m, H, ε, -, -, h⟩ := D.fresh v
  exact h.mixed (mem_singleton_self _)

/-- **Step (b), Eqs. (220) and (221).** For a choice `ξ` of replacements the source of the first pass is a
partial trace over the used sites. It is taken after the cut rotations at the opened disks. -/
theorem DiskPass.source_eq (exc : Finset (Vtx n)) (ξ : ∀ v, D.Ξ v) {Y : Vtx n → Op (Site L) q}
    (hY : ∀ v, SupportedOn (D.zone v) (Y v)) :
    D.core exc * (cprod excᶜ (fun v => Transport.ptrace (D.used v)
        ((D.M v (ξ v))ᴴ * D.M v (ξ v) * (D.g v * (D.g v)ᴴ))) * cprod exc Y) * (D.core exc)ᴴ =
      Transport.ptrace (excᶜ.biUnion D.used) (cprod excᶜ D.u * (D.outer exc *
        (D.opened exc ξ * cprod exc Y * (D.opened exc ξ)ᴴ) * (D.outer exc)ᴴ) * (cprod excᶜ D.u)ᴴ) := by
  classical
  have hu := D.used_subset
  set 𝕄 := cprod excᶜ fun v => D.M v (ξ v) with h𝕄
  set 𝔾 := cprod excᶜ D.g with h𝔾
  -- the supports
  have hM : ∀ v, SupportedOn (D.region v) (D.M v (ξ v)) := fun v =>
    (D.supp_M v _).mono ((hu v).trans (CutPass.N_subset_region v))
  have hg : ∀ v, SupportedOn (D.region v) (D.g v) := fun v => (D.supp_g v).mono (CutPass.zone_subset_region v)
  have hdr := CutPass.disjoint_region (P := D.toCutPass)
  have hd : Disjoint (exc.biUnion D.region) (excᶜ.biUnion D.region) :=
    CutPass.disjoint_biUnion_region disjoint_compl_right
  have hW : SupportedOn (exc.biUnion D.region) (D.outer exc) :=
    (CutPass.supportedOn_outer _).mono (biUnion_mono fun v _ => CutPass.zone_subset_region v)
  have hU : SupportedOn (excᶜ.biUnion D.region) (cprod excᶜ D.u) := supportedOn_cprod fun v hv =>
    (D.supp_u v).mono ((CutPass.zone_subset_region v).trans (subset_biUnion_of_mem D.region hv))
  have hYs : SupportedOn (exc.biUnion D.region) (cprod exc Y) := supportedOn_cprod fun v hv =>
    (hY v).mono ((CutPass.zone_subset_region v).trans (subset_biUnion_of_mem D.region hv))
  have hMG : SupportedOn (excᶜ.biUnion D.region) (𝕄 * 𝔾) :=
    (supportedOn_cprod fun v hv => (hM v).mono (subset_biUnion_of_mem D.region hv)).mul
      (supportedOn_cprod fun v hv => (hg v).mono (subset_biUnion_of_mem D.region hv))
  have hused : excᶜ.biUnion D.used ⊆ excᶜ.biUnion D.region :=
    biUnion_mono fun v _ => (hu v).trans (CutPass.N_subset_region v)
  -- the rotations cancel
  have hUU : cprod excᶜ D.u * (cprod excᶜ D.u)ᴴ = 1 :=
    Unitary.mul_star_self_of_mem (CutPass.unitary_cprod_u _)
  have h1 : cprod excᶜ D.u * (D.outer exc * D.opened exc ξ) = D.core exc * (𝕄 * 𝔾) := by
    have c1 := (hU.commute hW hd.symm).eq
    calc cprod excᶜ D.u * (D.outer exc * D.opened exc ξ)
        = (cprod excᶜ D.u * D.outer exc) * (cprod excᶜ D.u)ᴴ * (D.RO * cprod exc D.Rin) * 𝕄 * 𝔾 := by
          simp only [DiskPass.opened, Matrix.mul_assoc, h𝕄, h𝔾]
      _ = D.outer exc * (cprod excᶜ D.u * (cprod excᶜ D.u)ᴴ) * (D.RO * cprod exc D.Rin) * 𝕄 * 𝔾 := by
          rw [c1]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hUU, Matrix.mul_one]; simp only [CutPass.core, Matrix.mul_assoc]
  have h2 : cprod excᶜ D.u * (D.outer exc * (D.opened exc ξ * cprod exc Y * (D.opened exc ξ)ᴴ) *
      (D.outer exc)ᴴ) * (cprod excᶜ D.u)ᴴ =
      D.core exc * (𝕄 * 𝔾 * cprod exc Y * (𝕄 * 𝔾)ᴴ) * (D.core exc)ᴴ := by
    have h3 := congrArg conjTranspose h1
    simp only [conjTranspose_mul] at h3
    calc _ = cprod excᶜ D.u * (D.outer exc * D.opened exc ξ) * cprod exc Y *
          ((D.opened exc ξ)ᴴ * (D.outer exc)ᴴ * (cprod excᶜ D.u)ᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1, h3]; simp only [conjTranspose_mul, Matrix.mul_assoc]
  -- the outside amplitude does not touch the used sites
  have hcore : SupportedOn (excᶜ.biUnion D.used)ᶜ (D.core exc) := by
    refine (hW.compl_of_disjoint (hd.mono_right hused)).mul ((supportedOn_compl_biUnion fun v _ =>
      (D.supp_RO v).mono (compl_subset_compl.mpr (hu v))).mul
      (SupportedOn.compl_of_disjoint (X := exc.biUnion D.region) ?_ (hd.mono_right hused)))
    exact supportedOn_cprod fun v hv => (D.supp_Rin v).mono ((CutPass.N_subset_region v).trans
      (subset_biUnion_of_mem D.region hv))
  -- the inner operator is a product over the disks
  have h4 : 𝕄 * 𝔾 * cprod exc Y * (𝕄 * 𝔾)ᴴ =
      cprod excᶜ (fun v => D.M v (ξ v) * (D.g v * (D.g v)ᴴ) * (D.M v (ξ v))ᴴ) * cprod exc Y := by
    have hgg : ∀ v, SupportedOn (D.region v) (D.g v)ᴴ := fun v => (hg v).conjTranspose
    have c1 := (hYs.commute hMG.conjTranspose hd).eq
    rw [cprod_conj hdr hM fun v => (hg v).mul (hgg v), cprod_mul (commute_of_supp hdr hg hg)
      (commute_of_supp hdr hgg hgg) (commute_of_supp hdr hg hgg),
      ← conjTranspose_cprod (commute_of_supp hdr hg hg), Matrix.mul_assoc _ (cprod exc Y), c1]
    simp only [conjTranspose_mul, Matrix.mul_assoc, h𝕄, h𝔾]
  have h5 : ∀ v, SupportedOn (D.region v) (D.M v (ξ v) * (D.g v * (D.g v)ᴴ) * (D.M v (ξ v))ᴴ) := fun v =>
    ((hM v).mul ((hg v).mul (hg v).conjTranspose)).mul (hM v).conjTranspose
  rw [h2, h4, Transport.ptrace_apply, expect_mul_mul hcore hcore.conjTranspose, expect_mul_right _
    (hYs.compl_of_disjoint (hd.mono_right hused)), ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.smul_mul,
    ← Transport.ptrace_apply, ptrace_cprod hdr h5 fun v => (hu v).trans (CutPass.N_subset_region v)]
  congr 4
  funext v
  -- cyclicity
  rw [Matrix.mul_assoc (D.M v (ξ v)), Transport.ptrace_mul_comm (D.supp_M v (ξ v)), Matrix.mul_assoc
    (D.g v * (D.g v)ᴴ), Transport.ptrace_mul_comm ((D.supp_M v (ξ v)).conjTranspose.mul (D.supp_M v (ξ v)))]

end First

section Conclusion
variable {L : ℕ} [NeZero L] {q : ℕ} [NeZero q] {n : ℕ} [NeZero n] {sq : Site L → Vtx n}

/-- **Proposition 8 without pockets: assembly from two relative comparisons.** Let `D` be the first pass, with
one disk at every junction of an `n × n` mesh, and suppose that for every set `exc` of junctions and every
choice `ξ` of replacements the opened amplitude has a second pass at the edges without an end in `exc`. Then
`A A†` is a positive combination of branches with `c₁ + c₂ + 8` layers of unitaries and weak changes. In every
branch each ball of radius `ρ` contains a maximally mixed input spin.

The parameters are as follows. The mesh squares have diameter at most `r`, `hsq`. The two regroupings have the
lengths `l₁`, `l₂` and the thresholds `ζ₁`, `ζ₂`, and their exceptional groups have diameters at most `d₁`,
`d₂` in mesh units. The first diameter is at most `4 l₂`. The radius `ρ` is at least `(2 d₁ + d₂ + 7) r`. -/
theorem assembly {δ₁ Λ₁ δ₂ Λ₂ η η' ζ₁ ζ₂ : ℝ} {c₁ c₂ ρ r l₁ l₂ d₁ d₂ : ℕ}
    (D : DiskPass q sq δ₁ Λ₁ c₁ η ρ) (hC : ∀ exc ξ, Nonempty (CorridorPass D δ₂ Λ₂ c₂ exc ξ))
    (hsq : ∀ x y, Site.dist x y ≤ (supDist (sq x) (sq y) + 1) * r) (hρ : (2 * d₁ + d₂ + 7) * r ≤ ρ)
    (hn : 2 * d₁ + 2 ≤ n)
    (hl₁ : 2 ≤ l₁) (hζ₁ : 0 < ζ₁) (hζ₁' : ζ₁ < 1 / 2) (hδ₁ : 0 ≤ δ₁) (hδ₁' : δ₁ ≤ 1 / (2 * 10 ^ 6) / l₁ ^ 2)
    (hd₁ : 24 * l₁ * (1 + Real.log (1 / ζ₁)) ≤ d₁)
    (hl₂ : 2 ≤ l₂) (hζ₂ : 0 < ζ₂) (hζ₂' : ζ₂ < 1 / 2) (hδ₂ : 0 ≤ δ₂) (hδ₂' : δ₂ ≤ 1 / (3 * 10 ^ 6) / l₂ ^ 2)
    (hd₂ : 24 * l₂ * (1 + Real.log (1 / ζ₂)) ≤ d₂) (hsep : d₁ ≤ 4 * l₂)
    (hη : 6 * η ≤ η') (hη₁ : 2 * ζ₁ * Real.exp Λ₁ ≤ η') (hη₂ : 2 * ζ₂ * Real.exp Λ₂ ≤ η') :
    BranchSum (c₁ + c₂ + 8) ρ η' (D.A * D.Aᴴ) := by
  classical
  have hκ : ∀ p : Vtx n, #{v : Vtx n | id v = p} ≤ 1 := fun p => by
    simp only [id]
    rw [filter_eq']
    split_ifs <;> simp
  obtain ⟨m, w, Y, exc, F, hw, hY, hcl, hF, hcF, hres⟩ := D.toCutPass.exists_resolution
    (pos := id) hκ hl₁ hζ₁ hζ₁' hδ₁ (hδ₁'.trans_eq (by norm_num)) hd₁
  have h1 := hres 1 fun v => SupportedOn.one _
  simp only [Matrix.mul_one] at h1
  rw [h1]
  -- the radius
  have hr3 : 3 * r ≤ ρ := (Nat.mul_le_mul_right r (by omega)).trans hρ
  have hdiam : ∀ v, DiamLE (D.region v) ρ := fun v => diamLE_of_around hsq hr3 fun x hx => D.squares v x hx
  let a : Word (Site L) q := fun _ => 0
  refine branchSum_sum hw fun j => Prepared.branchSum (R := (exc j)ᶜ.biUnion fun v => {D.x₀ v}) (a := a) ?_
    fun x => ?_
  · -- one exceptional set
    rw [show c₁ + c₂ + 8 = c₁ + (c₂ + 8) by ring]
    refine Prepared.colored (color := D.color) (hcF j) (fun v v' h h' => ?_) (fun v => ⟨?_, ?_, ?_⟩) ?_
    · rw [(hF j v).1, (hF j v').1]; exact D.cone_disjoint v v' h h'
    · rw [(hF j v).1]; exact D.diam_cone v
    · exact (hF j v).2.trans hη₁
    · exact disjoint_empty_right _
    have h2 := CutPass.X_conj (P := D.toCutPass) (exc j) (fun v => (hY j v).2) (Y₀ := 1)
      fun v => SupportedOn.one _
    simp only [Matrix.mul_one] at h2
    rw [h2]
    -- the replacements
    have hne : ∀ v, Nonempty (D.Ξ v) := fun v =>
      nonempty_of_posDef (CutPass.posDef_S (P := D.toCutPass) hδ₁ v) (D.S_eq v)
    obtain ⟨E, _, b, ξ, hb, hexp⟩ := exists_expansion (fun v => (hne v).some) D.a_nonneg (Z := fun v =>
      D.zone v \ D.N v) (Q := fun v ξ => Transport.ptrace (D.used v)
        ((D.M v ξ)ᴴ * D.M v ξ * (D.g v * (D.g v)ᴴ)))
      (fun v v' h => (CutPass.disjoint_zone v v' h).mono sdiff_subset sdiff_subset)
      (fun v ξ => supportedOn_weight (D.supp_M v ξ) (D.supp_g v) (D.zone_inter_subset v)) (exc j)ᶜ
    have hS : cprod (exc j)ᶜ D.S = _ := (cprod_congr fun v _ => D.S_eq v).trans hexp
    rw [hS, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
    simp only [Matrix.smul_mul, Matrix.mul_smul]
    refine Prepared.sum hb fun e => ?_
    rw [D.source_eq (exc j) (ξ e) fun v => (hY j v).2]
    obtain ⟨C⟩ := hC (exc j) (ξ e)
    -- the second pass, the cut rotations and the insertion of the disks
    have h3 := C.prepared hsq hρ (by omega) (hcl j) (by omega) hl₂ hζ₂ hζ₂' hδ₂ hδ₂' hd₂ hsep hη hη₂
      (hY j) a
    have h4 := h3.unitaries (s := (exc j)ᶜ) (CutPass.disjoint_zone (P := D.toCutPass)) D.supp_u D.unitary_u
      (fun v _ => GateCalculus.diamLE_mono (hdiam v) (CutPass.zone_subset_region v) le_rfl) fun v hv => ?_
    · refine CutPass.insert (P := D.toCutPass) (k := c₂ + 5) (exc j)ᶜ D.fresh hη hdiam (F' := ∅)
        (fun v _ => disjoint_empty_right _) ?_
      rw [empty_union]
      exact h4
    · refine (disjoint_biUnion_right _ _ _).mpr fun v' _ => ?_
      rcases eq_or_ne v v' with rfl | h
      · refine disjoint_left.mpr fun x hx hx' => ?_
        obtain ⟨h5, h6⟩ := mem_sdiff.mp hx'
        exact h6 (D.zone_inter_subset v (mem_inter.mpr ⟨hx, h5⟩))
      · exact (D.disjoint v v' h).mono subset_union_left (sdiff_subset.trans subset_union_right)
  · -- a mixed spin near every site
    obtain ⟨v, hv, hxv⟩ := (hcl j).exists_notMem (by omega) hn (sq x)
    refine ⟨D.x₀ v, mem_biUnion.mpr ⟨v, mem_compl.mpr hv, mem_singleton_self _⟩, ?_⟩
    have h2 := supDist_of_mem_around (D.squares v (D.x₀ v) (mem_union_right _
      (mem_sdiff.mp (D.x₀_mem v)).1))
    have h3 := SeparatedSigns.supDist_triangle (sq x) v (sq (D.x₀ v))
    exact ((hsq x _).trans (Nat.mul_le_mul_right r (by omega))).trans hρ

end Conclusion

end GibbsDepth
