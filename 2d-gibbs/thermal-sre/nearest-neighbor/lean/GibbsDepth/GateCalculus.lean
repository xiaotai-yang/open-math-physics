import GibbsDepth.Gates
import GibbsDepth.LiebRobinson

/-!
# Calculus of ordered products of local gates

Tools for the products of invertible local gates in Sections 7, 11, 12, 17, 18 and 20. In
`gprod l` the first gate of the list is the leftmost factor. An operator `A` in
`(gprod l)⁻¹ A (gprod l)` meets the gates from the first one on, and in `(gprod l) A (gprod l)⁻¹`
from the last one on. Many results are stated for a list `l` of positions, a gate `G i` at each
position and a set `S i` that contains the support of `G i`, for the ordered product
`gprod (l.map G)`. For a list of gates take the gates as positions, `G = id` and `S = Gate.supp`.

1. **Algebra.** `gprod_append`, `gprod_mul_ginv`, `ginv_eq_gprod`, `conjTranspose_gprod`,
   `ginv_eq_conjTranspose`, `supportedOn_gprod`. `Gate.group` multiplies a list into one gate.
2. **Commutation.** `Gate.commute`, `DisjointLayer.gprod_perm`, `Layered.filter`,
   `IsBranch.filter`, `gprod_eq_filter_mul_filter`, `gprod_eq_flatMap_blocks`, `gprod_map_idle`.
3. **Cones.** `reached S D l Z` lists the positions that are marked by `D` or reached from `Z`.
   `conj_eq_reached` is the cancellation of all others, with the special cases `conj_eq_hit` for one
   list and `ratio_eq_right` for a ratio. On the torus `nbhd Z r` is the `r`-neighborhood of `Z`,
   `TotalDiamLE S ls R` says that the diameters of the disjoint layers `ls` sum to at most `R`, and
   cones have radius `R`, see `cone_subset_nbhd` and `TotalDiamLE.reached_subset`.
4. **Ratios.** `ratio_eq_left`, `ratio_eq_right`, `ratio_delete_eq_left` and the gates
   `Gate.ratioLeft`, `Gate.ratioRight`, for two lists that differ at the marked positions only.
5. **Norms.** `norm_gprod_le_exp`, `Gate.size_group_le`, `norm_conj_le`. `Gate.conj l g` is the gate
   `(gprod l)⁻¹ g (gprod l)` and `Gate.push l g` is `(gprod l) g (gprod l)⁻¹`, with
   `Gate.size_conj_le`. Telescoping for one gate is `gprod_replace_left`, `gprod_replace_right`, and
   for many gates `gprod_eq_moveLeft_mul`, `Gate.size_ratioLeft_le_of_cost`.
   `gprod_eq_marked_mul_unmarked` collects the marked gates of a list on one side.
6. **Layering.** `exists_layers`, `exists_layers_of_level`, `exists_coloring`,
   `exists_layers_of_commute`, and the versions `exists_index_layers…` for lists of positions.
7. **Commuting layers** with overlapping supports: `conj_eq_layerReached`,
   `layerReached_subset_nbhd`, and `IsBranch.exists_weak_mul_unitary`, which separates the unitary
   frame of a branch product.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

/-! ### 0. Unions of supports over a list of positions -/

section SuppUnion
variable {V ι : Type*} [DecidableEq V] {S : ι → Finset V} {l l' : List ι} {i : ι} {Z : Finset V}

/-- The union of the sets `S i` over a list of positions. For a list of gates take
`S = Gate.supp`. -/
def suppUnion (S : ι → Finset V) (l : List ι) : Finset V := (l.map S).foldr (· ∪ ·) ∅

@[simp] theorem suppUnion_nil : suppUnion S [] = ∅ := rfl

@[simp] theorem suppUnion_cons : suppUnion S (i :: l) = S i ∪ suppUnion S l := rfl

theorem mem_suppUnion {x : V} : x ∈ suppUnion S l ↔ ∃ i ∈ l, x ∈ S i := by
  induction l with
  | nil => simp
  | cons j l ih => simp [ih]

@[simp] theorem suppUnion_append (l l' : List ι) :
    suppUnion S (l ++ l') = suppUnion S l ∪ suppUnion S l' := by
  ext x; simp [mem_suppUnion, or_and_right, exists_or]

theorem suppUnion_subset_iff : suppUnion S l ⊆ Z ↔ ∀ i ∈ l, S i ⊆ Z := by
  constructor
  · exact fun h i hi x hx => h (mem_suppUnion.mpr ⟨i, hi, hx⟩)
  · intro h x hx
    obtain ⟨i, hi, hx⟩ := mem_suppUnion.mp hx
    exact h i hi hx

theorem subset_suppUnion (hi : i ∈ l) : S i ⊆ suppUnion S l :=
  suppUnion_subset_iff.mp Subset.rfl i hi

theorem suppUnion_mono (h : l ⊆ l') : suppUnion S l ⊆ suppUnion S l' :=
  suppUnion_subset_iff.mpr fun _ hi => subset_suppUnion (h hi)

theorem suppUnion_congr_mem (h : ∀ i, i ∈ l ↔ i ∈ l') : suppUnion S l = suppUnion S l' :=
  (suppUnion_mono fun i hi => (h i).mp hi).antisymm (suppUnion_mono fun i hi => (h i).mpr hi)

@[simp] theorem suppUnion_reverse (l : List ι) : suppUnion S l.reverse = suppUnion S l :=
  suppUnion_congr_mem fun _ => List.mem_reverse

theorem suppUnion_perm (h : l.Perm l') : suppUnion S l = suppUnion S l' :=
  suppUnion_congr_mem fun _ => h.mem_iff

theorem suppUnion_map {κ : Type*} (f : κ → ι) (l : List κ) :
    suppUnion S (l.map f) = suppUnion (fun k => S (f k)) l := by
  simp [suppUnion, List.map_map, Function.comp_def]

theorem disjoint_suppUnion_left : Disjoint (suppUnion S l) Z ↔ ∀ i ∈ l, Disjoint (S i) Z := by
  simp only [Finset.disjoint_left, mem_suppUnion]
  exact ⟨fun h i hi x hx => h ⟨i, hi, hx⟩, fun h x ⟨i, hi, hx⟩ => h i hi hx⟩

theorem disjoint_suppUnion_right : Disjoint Z (suppUnion S l) ↔ ∀ i ∈ l, Disjoint Z (S i) := by
  simp only [disjoint_comm (a := Z), disjoint_suppUnion_left]

end SuppUnion

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {ι : Type*}

/-! ### 1. Algebra of ordered products -/

section Algebra
variable {g h : Gate V q} {l l' l₁ l₂ : List (Gate V q)} {Z : Finset V} {A B : Op V q}

@[ext] theorem Gate.ext (h1 : g.supp = h.supp) (h2 : g.op = h.op) (h3 : g.inv = h.inv) : g = h := by
  cases g; cases h; simp_all

@[simp] theorem gprod_nil : gprod ([] : List (Gate V q)) = 1 := rfl

@[simp] theorem ginv_nil : ginv ([] : List (Gate V q)) = 1 := rfl

@[simp] theorem gprod_cons (g : Gate V q) (l : List (Gate V q)) :
    gprod (g :: l) = g.op * gprod l := by simp [gprod]

@[simp] theorem ginv_cons (g : Gate V q) (l : List (Gate V q)) :
    ginv (g :: l) = ginv l * g.inv := by simp [ginv]

theorem gprod_append (l₁ l₂ : List (Gate V q)) : gprod (l₁ ++ l₂) = gprod l₁ * gprod l₂ := by
  simp [gprod]

theorem ginv_append (l₁ l₂ : List (Gate V q)) : ginv (l₁ ++ l₂) = ginv l₂ * ginv l₁ := by
  simp [ginv]

theorem gprod_singleton (g : Gate V q) : gprod [g] = g.op := by simp [gprod]

theorem ginv_singleton (g : Gate V q) : ginv [g] = g.inv := by simp [ginv]

theorem gprod_flatten (ls : List (List (Gate V q))) : gprod ls.flatten = (ls.map gprod).prod := by
  induction ls with
  | nil => rfl
  | cons l ls ih => rw [List.flatten_cons, gprod_append, ih, List.map_cons, List.prod_cons]

theorem ginv_flatten (ls : List (List (Gate V q))) :
    ginv ls.flatten = (ls.reverse.map ginv).prod := by
  induction ls with
  | nil => rfl
  | cons l ls ih => rw [List.flatten_cons, ginv_append, ih]; simp

@[simp] theorem gprod_mul_ginv (l : List (Gate V q)) : gprod l * ginv l = 1 := by
  induction l with
  | nil => simp
  | cons g l ih =>
    rw [gprod_cons, ginv_cons, mul_assoc, ← mul_assoc (gprod l), ih, one_mul, g.op_inv]

@[simp] theorem ginv_mul_gprod (l : List (Gate V q)) : ginv l * gprod l = 1 :=
  mul_eq_one_comm.mp (gprod_mul_ginv l)

@[simp] theorem gprod_mul_ginv_mul (l : List (Gate V q)) (A : Op V q) :
    gprod l * (ginv l * A) = A := by rw [← mul_assoc, gprod_mul_ginv, one_mul]

@[simp] theorem ginv_mul_gprod_mul (l : List (Gate V q)) (A : Op V q) :
    ginv l * (gprod l * A) = A := by rw [← mul_assoc, ginv_mul_gprod, one_mul]

@[simp] theorem mul_gprod_mul_ginv (A : Op V q) (l : List (Gate V q)) :
    A * gprod l * ginv l = A := by rw [mul_assoc, gprod_mul_ginv, mul_one]

@[simp] theorem mul_ginv_mul_gprod (A : Op V q) (l : List (Gate V q)) :
    A * ginv l * gprod l = A := by rw [mul_assoc, ginv_mul_gprod, mul_one]

/-! #### Inverses, adjoints and unitary lists -/

@[simp] theorem Gate.symm_symm (g : Gate V q) : g.symm.symm = g := rfl

@[simp] theorem Gate.adj_adj (g : Gate V q) : g.adj.adj = g := by
  cases g; simp [Gate.adj]

/-- The inverse of an ordered product is the ordered product of the inverse gates, reversed. -/
theorem ginv_eq_gprod (l : List (Gate V q)) : ginv l = gprod (l.reverse.map Gate.symm) := by
  rw [ginv, gprod, List.map_map]; rfl

theorem gprod_eq_ginv (l : List (Gate V q)) : gprod l = ginv (l.reverse.map Gate.symm) := by
  rw [ginv, gprod, ← List.map_reverse, List.reverse_reverse, List.map_map]; rfl

theorem gprod_map_symm (l : List ι) (G : ι → Gate V q) :
    gprod (l.map fun i => (G i).symm) = ginv (l.reverse.map G) := by
  rw [ginv_eq_gprod, ← List.map_reverse, List.reverse_reverse, List.map_map]; rfl

theorem ginv_map_symm (l : List ι) (G : ι → Gate V q) :
    ginv (l.map fun i => (G i).symm) = gprod (l.reverse.map G) := by
  rw [gprod_eq_ginv, ← List.map_reverse, List.reverse_reverse, List.map_map]; rfl

/-- The adjoint of an ordered product is the ordered product of the adjoint gates, reversed. -/
theorem conjTranspose_gprod (l : List (Gate V q)) :
    (gprod l)ᴴ = gprod (l.reverse.map Gate.adj) := by
  induction l with
  | nil => simp
  | cons g l ih => rw [gprod_cons, conjTranspose_mul, ih]; simp [gprod_append]; rfl

theorem conjTranspose_ginv (l : List (Gate V q)) :
    (ginv l)ᴴ = ginv (l.reverse.map Gate.adj) := by
  induction l with
  | nil => simp
  | cons g l ih => rw [ginv_cons, conjTranspose_mul, ih]; simp [ginv_append]; rfl

theorem Gate.IsUnitary.inv_eq (hg : g.IsUnitary) : g.inv = g.opᴴ := by
  have h1 : g.opᴴ * g.op = 1 := Unitary.star_mul_self_of_mem hg
  calc g.inv = g.opᴴ * g.op * g.inv := by rw [h1, one_mul]
    _ = g.opᴴ := by rw [mul_assoc, g.op_inv, mul_one]

theorem Gate.IsUnitary.symm (hg : g.IsUnitary) : g.symm.IsUnitary := by
  change g.inv ∈ unitary (Op V q)
  rw [hg.inv_eq]
  exact Unitary.star_mem hg

theorem Gate.IsUnitary.adj (hg : g.IsUnitary) : g.adj.IsUnitary := Unitary.star_mem hg

theorem Gate.isUnitary_idle (Z : Finset V) : (Gate.idle Z : Gate V q).IsUnitary :=
  one_mem (unitary (Op V q))

theorem gprod_mem_unitary (h : ∀ g ∈ l, g.IsUnitary) : gprod l ∈ unitary (Op V q) :=
  list_prod_mem fun A hA => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hA
    exact h g hg

theorem ginv_mem_unitary (h : ∀ g ∈ l, g.IsUnitary) : ginv l ∈ unitary (Op V q) :=
  list_prod_mem fun A hA => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hA
    exact (h g (List.mem_reverse.mp hg)).symm

/-- For unitary gates the inverse of the ordered product is its adjoint. -/
theorem ginv_eq_conjTranspose (h : ∀ g ∈ l, g.IsUnitary) : ginv l = (gprod l)ᴴ := by
  have h1 : (gprod l)ᴴ * gprod l = 1 := Unitary.star_mul_self_of_mem (gprod_mem_unitary h)
  calc ginv l = (gprod l)ᴴ * gprod l * ginv l := by rw [h1, one_mul]
    _ = (gprod l)ᴴ := by rw [mul_assoc, gprod_mul_ginv, mul_one]

/-! #### Invertibility -/

theorem isUnit_gprod (l : List (Gate V q)) : IsUnit (gprod l) :=
  ⟨⟨gprod l, ginv l, gprod_mul_ginv l, ginv_mul_gprod l⟩, rfl⟩

theorem isUnit_ginv (l : List (Gate V q)) : IsUnit (ginv l) :=
  ⟨⟨ginv l, gprod l, ginv_mul_gprod l, gprod_mul_ginv l⟩, rfl⟩

theorem inv_gprod (l : List (Gate V q)) : (gprod l)⁻¹ = ginv l :=
  Matrix.inv_eq_right_inv (gprod_mul_ginv l)

theorem inv_ginv (l : List (Gate V q)) : (ginv l)⁻¹ = gprod l :=
  Matrix.inv_eq_right_inv (ginv_mul_gprod l)

theorem gprod_eq_iff_ginv_eq : gprod l = gprod l' ↔ ginv l = ginv l' :=
  ⟨fun h => by rw [← inv_gprod, h, inv_gprod], fun h => by rw [← inv_ginv, h, inv_ginv]⟩

/-- Equal products have equal inverses. -/
theorem ginv_congr (h : gprod l = gprod l') : ginv l = ginv l' := gprod_eq_iff_ginv_eq.mp h

theorem gprod_congr (h : ginv l = ginv l') : gprod l = gprod l' := gprod_eq_iff_ginv_eq.mpr h

theorem gprod_mul_eq_iff : gprod l * A = B ↔ A = ginv l * B :=
  ⟨fun h => by rw [← h, ginv_mul_gprod_mul], fun h => by rw [h, gprod_mul_ginv_mul]⟩

theorem ginv_mul_eq_iff : ginv l * A = B ↔ A = gprod l * B :=
  ⟨fun h => by rw [← h, gprod_mul_ginv_mul], fun h => by rw [h, ginv_mul_gprod_mul]⟩

theorem mul_gprod_eq_iff : A * gprod l = B ↔ A = B * ginv l :=
  ⟨fun h => by rw [← h, mul_gprod_mul_ginv], fun h => by rw [h, mul_ginv_mul_gprod]⟩

theorem mul_ginv_eq_iff : A * ginv l = B ↔ A = B * gprod l :=
  ⟨fun h => by rw [← h, mul_ginv_mul_gprod], fun h => by rw [h, mul_gprod_mul_ginv]⟩

/-! #### Supports of products, and grouping a list into one gate -/

theorem supportedOn_gprod (h : ∀ g ∈ l, g.supp ⊆ Z) : SupportedOn Z (gprod l) :=
  SupportedOn.list_prod fun A hA => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hA
    exact g.supp_op.mono (h g hg)

theorem supportedOn_ginv (h : ∀ g ∈ l, g.supp ⊆ Z) : SupportedOn Z (ginv l) :=
  SupportedOn.list_prod fun A hA => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hA
    exact g.supp_inv.mono (h g (List.mem_reverse.mp hg))

/-- A list of gates in `Z`, multiplied into one gate with declared support `Z`. -/
@[simps] def Gate.group (Z : Finset V) (l : List (Gate V q)) (h : ∀ g ∈ l, g.supp ⊆ Z) :
    Gate V q where
  supp := Z
  op := gprod l
  inv := ginv l
  supp_op := supportedOn_gprod h
  supp_inv := supportedOn_ginv h
  op_inv := gprod_mul_ginv l
  inv_op := ginv_mul_gprod l

/-- A list of gates, multiplied into one gate on the union of the supports. -/
@[simps!] def Gate.ofList (l : List (Gate V q)) : Gate V q :=
  Gate.group (suppUnion Gate.supp l) l fun _ hg => subset_suppUnion hg

/-- The product `g h` as a gate on the union of the two supports. -/
@[simps] def Gate.mul (g h : Gate V q) : Gate V q where
  supp := g.supp ∪ h.supp
  op := g.op * h.op
  inv := h.inv * g.inv
  supp_op := (g.supp_op.mono subset_union_left).mul (h.supp_op.mono subset_union_right)
  supp_inv := (h.supp_inv.mono subset_union_right).mul (g.supp_inv.mono subset_union_left)
  op_inv := by rw [mul_assoc, ← mul_assoc h.op, h.op_inv, one_mul, g.op_inv]
  inv_op := by rw [mul_assoc, ← mul_assoc g.inv, g.inv_op, one_mul, h.inv_op]

/-- The same gate with a larger declared support. -/
@[simps] def Gate.widen (g : Gate V q) (Z : Finset V) (h : g.supp ⊆ Z) : Gate V q where
  supp := Z
  op := g.op
  inv := g.inv
  supp_op := g.supp_op.mono h
  supp_inv := g.supp_inv.mono h
  op_inv := g.op_inv
  inv_op := g.inv_op

/-- A gate from a one-sided inverse. The inverse has the same support automatically. -/
@[simps] def Gate.ofMulEqOne (Z : Finset V) (A B : Op V q) (hA : SupportedOn Z A)
    (h : A * B = 1) : Gate V q where
  supp := Z
  op := A
  inv := B
  supp_op := hA
  supp_inv := hA.of_mul_eq_one h
  op_inv := h
  inv_op := mul_eq_one_comm.mp h

/-- A unitary matrix supported on `Z` as a gate. -/
@[simps!] def Gate.ofUnitary (Z : Finset V) (U : Op V q) (hZ : SupportedOn Z U)
    (hU : U ∈ unitary (Op V q)) : Gate V q :=
  Gate.ofMulEqOne Z U Uᴴ hZ (Unitary.mul_star_self_of_mem hU)

theorem Gate.isUnitary_ofUnitary (Z : Finset V) (U : Op V q) (hZ : SupportedOn Z U)
    (hU : U ∈ unitary (Op V q)) : (Gate.ofUnitary Z U hZ hU).IsUnitary := hU

/-- Multiplying out each group does not change the product. -/
theorem gprod_map_ofList (ls : List (List (Gate V q))) :
    gprod (ls.map Gate.ofList) = gprod ls.flatten := by
  rw [gprod_flatten, gprod, List.map_map]; rfl

theorem ginv_map_ofList (ls : List (List (Gate V q))) :
    ginv (ls.map Gate.ofList) = ginv ls.flatten := by
  rw [ginv_flatten, ginv, ← List.map_reverse, List.map_map]; rfl

/-- The same for groups with chosen supports, indexed by a list of positions. -/
theorem gprod_map_group (l : List ι) (Z : ι → Finset V) (m : ι → List (Gate V q))
    (h : ∀ i, ∀ g ∈ m i, g.supp ⊆ Z i) :
    gprod (l.map fun i => Gate.group (Z i) (m i) (h i)) = gprod (l.flatMap m) := by
  rw [List.flatMap, gprod_flatten, gprod, List.map_map, List.map_map]; rfl

theorem ginv_map_group (l : List ι) (Z : ι → Finset V) (m : ι → List (Gate V q))
    (h : ∀ i, ∀ g ∈ m i, g.supp ⊆ Z i) :
    ginv (l.map fun i => Gate.group (Z i) (m i) (h i)) = ginv (l.flatMap m) := by
  rw [List.flatMap, ginv_flatten, ginv, ← List.map_reverse, ← List.map_reverse, List.map_map,
    List.map_map]; rfl

end Algebra

/-! ### 2. Commutation and layers -/

section Commutation
variable {g h : Gate V q} {l l' l₁ l₂ : List (Gate V q)} {Z : Finset V} {A B : Op V q}

/-- Gates with disjoint supports commute. -/
theorem Gate.commute (hd : Disjoint g.supp h.supp) : Commute g.op h.op :=
  g.supp_op.commute h.supp_op hd

theorem Gate.commute_op_inv (hd : Disjoint g.supp h.supp) : Commute g.op h.inv :=
  g.supp_op.commute h.supp_inv hd

theorem Gate.commute_inv_op (hd : Disjoint g.supp h.supp) : Commute g.inv h.op :=
  g.supp_inv.commute h.supp_op hd

theorem Gate.commute_inv (hd : Disjoint g.supp h.supp) : Commute g.inv h.inv :=
  g.supp_inv.commute h.supp_inv hd

/-- If `A` commutes with a gate, it commutes with the inverse gate. -/
theorem Gate.commute_inv_of_commute (hc : Commute A g.op) : Commute A g.inv := by
  have h1 : g.inv * (A * g.op) * g.inv = g.inv * (g.op * A) * g.inv := by rw [hc.eq]
  rw [← mul_assoc g.inv g.op, g.inv_op, one_mul, mul_assoc, mul_assoc, g.op_inv, mul_one] at h1
  exact h1.symm

/-- If two gates commute, so do their inverses. -/
theorem Gate.commute_inv_inv_of_commute (hc : Commute g.op h.op) : Commute g.inv h.inv :=
  Gate.commute_inv_of_commute (Gate.commute_inv_of_commute hc.symm).symm

theorem commute_gprod (h : ∀ g ∈ l, Commute A g.op) : Commute A (gprod l) :=
  Commute.list_prod_right _ _ fun B hB => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hB
    exact h g hg

theorem commute_ginv (h : ∀ g ∈ l, Commute A g.op) : Commute A (ginv l) :=
  Commute.list_prod_right _ _ fun B hB => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hB
    exact Gate.commute_inv_of_commute (h g (List.mem_reverse.mp hg))

/-- An operator commutes with a product of gates whose supports it misses. -/
theorem commute_gprod_of_disjoint (hA : SupportedOn Z A) (h : ∀ g ∈ l, Disjoint g.supp Z) :
    Commute A (gprod l) :=
  commute_gprod fun g hg => hA.commute g.supp_op (h g hg).symm

theorem commute_ginv_of_disjoint (hA : SupportedOn Z A) (h : ∀ g ∈ l, Disjoint g.supp Z) :
    Commute A (ginv l) :=
  commute_ginv fun g hg => hA.commute g.supp_op (h g hg).symm

/-- Gates that miss the support of `A` cancel in a conjugation of `A`. -/
theorem conj_eq_self_of_disjoint (hA : SupportedOn Z A) (h : ∀ g ∈ l, Disjoint g.supp Z) :
    ginv l * A * gprod l = A := by
  rw [← (commute_ginv_of_disjoint hA h).eq, mul_ginv_mul_gprod]

theorem conj_eq_self_of_disjoint' (hA : SupportedOn Z A) (h : ∀ g ∈ l, Disjoint g.supp Z) :
    gprod l * A * ginv l = A := by
  rw [← (commute_gprod_of_disjoint hA h).eq, mul_gprod_mul_ginv]

/-! #### Reordering -/

/-- Pairwise commuting gates may be permuted. -/
theorem gprod_perm_of_commute (hc : l.Pairwise fun g h => Commute g.op h.op) (hp : l.Perm l') :
    gprod l = gprod l' :=
  (hp.map Gate.op).prod_eq' (List.pairwise_map.mpr hc)

theorem ginv_perm_of_commute (hc : l.Pairwise fun g h => Commute g.op h.op) (hp : l.Perm l') :
    ginv l = ginv l' :=
  ginv_congr (gprod_perm_of_commute hc hp)

theorem DisjointLayer.pairwise_commute (h : DisjointLayer l) :
    l.Pairwise fun g h => Commute g.op h.op := h.imp Gate.commute

/-- The gates of a disjoint layer may be permuted. -/
theorem DisjointLayer.gprod_perm (h : DisjointLayer l) (hp : l.Perm l') : gprod l = gprod l' :=
  gprod_perm_of_commute h.pairwise_commute hp

theorem DisjointLayer.ginv_perm (h : DisjointLayer l) (hp : l.Perm l') : ginv l = ginv l' :=
  ginv_perm_of_commute h.pairwise_commute hp

theorem DisjointLayer.perm (h : DisjointLayer l) (hp : l.Perm l') : DisjointLayer l' :=
  (hp.pairwise_iff fun h => h.symm).mp h

theorem DisjointLayer.sublist (h : DisjointLayer l) (hs : l'.Sublist l) : DisjointLayer l' :=
  List.Pairwise.sublist hs h

theorem DisjointLayer.filter (h : DisjointLayer l) (p : Gate V q → Bool) :
    DisjointLayer (l.filter p) := h.sublist List.filter_sublist

theorem DisjointLayer.reverse (h : DisjointLayer l) : DisjointLayer l.reverse :=
  h.perm l.reverse_perm.symm

theorem disjointLayer_nil : DisjointLayer ([] : List (Gate V q)) := List.Pairwise.nil

theorem disjointLayer_singleton (g : Gate V q) : DisjointLayer [g] := List.pairwise_singleton _ g

/-- A map that does not enlarge supports keeps a layer disjoint. -/
theorem DisjointLayer.map (h : DisjointLayer l) (f : Gate V q → Gate V q)
    (hf : ∀ g ∈ l, (f g).supp ⊆ g.supp) : DisjointLayer (l.map f) :=
  List.pairwise_map.mpr <| h.imp_of_mem fun hg hg' hd =>
    disjoint_of_subset_left (hf _ hg) (disjoint_of_subset_right (hf _ hg') hd)

theorem disjointLayer_map_iff {G : ι → Gate V q} {l : List ι} :
    DisjointLayer (l.map G) ↔ l.Pairwise fun i j => Disjoint (G i).supp (G j).supp :=
  List.pairwise_map

/-- **Splitting a list.** If every unmarked gate commutes with the later marked ones, the marked
gates can be moved to the left. -/
theorem gprod_eq_filter_mul_filter (p : ι → Bool) (G : ι → Gate V q) (l : List ι)
    (h : l.Pairwise fun i j => p i = false → p j = true → Commute (G i).op (G j).op) :
    gprod (l.map G) = gprod ((l.filter p).map G) * gprod ((l.filter fun i => !p i).map G) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.pairwise_cons] at h
    rw [List.map_cons, gprod_cons, ih h.2]
    cases hi : p i
    · have hc : Commute (G i).op (gprod ((l.filter p).map G)) := commute_gprod fun g hg => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
        exact h.1 j (List.mem_filter.mp hj).1 hi (List.mem_filter.mp hj).2
      rw [List.filter_cons_of_neg (by simp [hi]), List.filter_cons_of_pos (by simp [hi]),
        List.map_cons, gprod_cons, ← mul_assoc, hc.eq, mul_assoc]
    · rw [List.filter_cons_of_pos hi, List.filter_cons_of_neg (by simp [hi]), List.map_cons,
        gprod_cons, mul_assoc]

/-- **Grouping into blocks.** If gates in different blocks commute, the gates of each block can be
collected in their inherited order, and the blocks can be taken in any order. With
`gprod_map_group` this gives one gate for every block. -/
theorem gprod_eq_flatMap_blocks {κ : Type*} [DecidableEq κ] (β : ι → κ) (bs : List κ)
    (hbs : bs.Nodup) (G : ι → Gate V q) (l : List ι) (hβ : ∀ i ∈ l, β i ∈ bs)
    (h : l.Pairwise fun i j => β i ≠ β j → Commute (G i).op (G j).op) :
    gprod (l.map G) = gprod (bs.flatMap fun b => (l.filter fun i => β i = b).map G) := by
  induction bs generalizing l with
  | nil =>
    cases l with
    | nil => rfl
    | cons i l => exact absurd (hβ i List.mem_cons_self) List.not_mem_nil
  | cons b bs ih =>
    rw [List.nodup_cons] at hbs
    have h1 := ih hbs.2 (l.filter fun i => !decide (β i = b)) (fun i hi => by
      obtain ⟨h1, h2⟩ := List.mem_filter.mp hi
      exact (List.mem_cons.mp (hβ i h1)).resolve_left (by simpa using h2))
      (h.sublist List.filter_sublist)
    rw [List.flatMap_cons, gprod_append, gprod_eq_filter_mul_filter (fun i => decide (β i = b)) G l
      (h.imp fun h1 h2 h3 => h1 fun h4 =>
        of_decide_eq_false h2 (h4.trans (of_decide_eq_true h3))), h1]
    congr 2
    refine List.flatMap_congr fun b' hb' => ?_
    have hne : b' ≠ b := fun h => hbs.1 (h ▸ hb')
    rw [List.filter_filter]
    exact congrArg _ (List.filter_congr fun i _ => by
      by_cases h1 : β i = b' <;> simp [h1, hne])

theorem GateCalculus.supp_subset_of_mem_block {κ : Type*} [DecidableEq κ] {β : ι → κ}
    {Z : κ → Finset V} {G : ι → Gate V q} {l : List ι} (hZ : ∀ i ∈ l, (G i).supp ⊆ Z (β i))
    (b : κ) : ∀ g ∈ (l.filter fun i => β i = b).map G, g.supp ⊆ Z b := fun g hg => by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
  obtain ⟨h1, h2⟩ := List.mem_filter.mp hi
  exact (by simpa using h2 : β i = b) ▸ hZ i h1

/-- The same with the block `b` as one gate on `Z b`. -/
theorem gprod_eq_blocks {κ : Type*} [DecidableEq κ] (β : ι → κ) (bs : List κ) (hbs : bs.Nodup)
    (Z : κ → Finset V) (G : ι → Gate V q) (l : List ι) (hβ : ∀ i ∈ l, β i ∈ bs)
    (hZ : ∀ i ∈ l, (G i).supp ⊆ Z (β i))
    (h : l.Pairwise fun i j => β i ≠ β j → Commute (G i).op (G j).op) :
    gprod (l.map G) = gprod (bs.map fun b => Gate.group (Z b)
      ((l.filter fun i => β i = b).map G) (GateCalculus.supp_subset_of_mem_block hZ b)) := by
  rw [gprod_eq_flatMap_blocks β bs hbs G l hβ h, gprod_map_group]

/-! #### Deleting gates -/

/-- Gates equal to the identity can be deleted. -/
theorem gprod_filter_of_op_eq_one (p : Gate V q → Bool) (h : ∀ g ∈ l, p g = false → g.op = 1) :
    gprod (l.filter p) = gprod l := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    have ih := ih fun g' hg' => h g' (List.mem_cons_of_mem _ hg')
    cases hg : p g
    · rw [List.filter_cons_of_neg (by simp [hg]), ih, gprod_cons, h g List.mem_cons_self hg,
        one_mul]
    · rw [List.filter_cons_of_pos hg, gprod_cons, gprod_cons, ih]

theorem ginv_filter_of_op_eq_one (p : Gate V q → Bool) (h : ∀ g ∈ l, p g = false → g.op = 1) :
    ginv (l.filter p) = ginv l := ginv_congr (gprod_filter_of_op_eq_one p h)

/-- Replacing gates by placeholders is the same as deleting them. -/
theorem gprod_map_idle (p : ι → Bool) (Z : ι → Finset V) (G : ι → Gate V q) (l : List ι) :
    gprod (l.map fun i => if p i then G i else Gate.idle (Z i)) = gprod ((l.filter p).map G) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons, gprod_cons, ih]
    cases hi : p i
    · rw [List.filter_cons_of_neg (by simp [hi]), if_neg (by simp)]
      exact one_mul _
    · rw [List.filter_cons_of_pos hi, List.map_cons, gprod_cons, if_pos rfl]

theorem ginv_map_idle (p : ι → Bool) (Z : ι → Finset V) (G : ι → Gate V q) (l : List ι) :
    ginv (l.map fun i => if p i then G i else Gate.idle (Z i)) = ginv ((l.filter p).map G) :=
  ginv_congr (gprod_map_idle p Z G l)

/-- Filtering inside each layer is the same as filtering the whole list. -/
theorem flatten_map_filter (p : ι → Bool) (ls : List (List ι)) :
    (ls.map (List.filter p)).flatten = ls.flatten.filter p := List.filter_flatten.symm

end Commutation

section LayeredLists
variable {L k k' r r' : ℕ} [NeZero L] {η η' : ℝ} {ls ls' : List (List (Gate (Site L) q))}

theorem Layered.mono (h : Layered k r ls) (hk : k ≤ k') (hr : r ≤ r') : Layered k' r' ls :=
  ⟨h.1.trans hk, fun l hl => ⟨(h.2 l hl).1, fun g hg x hx y hy =>
    ((h.2 l hl).2 g hg x hx y hy).trans hr⟩⟩

/-- Layerwise sublists of a layered list are layered. -/
theorem Layered.sublist (h : Layered k r ls) (hs : List.Forall₂ List.Sublist ls' ls) :
    Layered k r ls' := by
  refine ⟨hs.length_eq.trans_le h.1, fun l hl => ?_⟩
  obtain ⟨m, hm, hlm⟩ : ∃ m ∈ ls, l.Sublist m := by
    clear h
    induction hs with
    | nil => simp at hl
    | cons h1 _ ih =>
      rcases List.mem_cons.mp hl with rfl | hl
      · exact ⟨_, List.mem_cons_self, h1⟩
      · obtain ⟨m, hm, hlm⟩ := ih hl
        exact ⟨m, List.mem_cons_of_mem _ hm, hlm⟩
  exact ⟨(h.2 m hm).1.sublist hlm, fun g hg => (h.2 m hm).2 g (hlm.subset hg)⟩

/-- Filtering inside each layer keeps a list layered. -/
theorem Layered.filter (h : Layered k r ls) (p : Gate (Site L) q → Bool) :
    Layered k r (ls.map (List.filter p)) :=
  h.sublist <| List.forall₂_map_left_iff.mpr <| List.forall₂_same.mpr fun _ _ =>
    List.filter_sublist

theorem Layered.append {ls₁ ls₂ : List (List (Gate (Site L) q))} (h₁ : Layered k r ls₁)
    (h₂ : Layered k' r ls₂) : Layered (k + k') r (ls₁ ++ ls₂) := by
  refine ⟨by rw [List.length_append]; exact add_le_add h₁.1 h₂.1, fun l hl => ?_⟩
  rcases List.mem_append.mp hl with hl | hl
  exacts [h₁.2 l hl, h₂.2 l hl]

/-- Reversing the layers and the gates inside them keeps a list layered. -/
theorem Layered.reverse (h : Layered k r ls) : Layered k r (ls.map List.reverse).reverse := by
  refine ⟨by simpa using h.1, fun l hl => ?_⟩
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hl)
  exact ⟨(h.2 m hm).1.reverse, fun g hg => (h.2 m hm).2 g (List.mem_reverse.mp hg)⟩

theorem Layered.diamLE (h : Layered k r ls) {g : Gate (Site L) q} (hg : g ∈ ls.flatten) :
    DiamLE g.supp r := by
  obtain ⟨l, hl, hgl⟩ := List.mem_flatten.mp hg
  exact (h.2 l hl).2 g hgl

theorem IsBranch.mono (h : IsBranch k r η ls) (hk : k ≤ k') (hr : r ≤ r') (hη : η ≤ η') :
    IsBranch k' r' η' ls :=
  ⟨h.1.mono hk hr, fun g hg => (h.2 g hg).imp_right fun h => h.trans hη⟩

theorem IsBranch.sublist (h : IsBranch k r η ls) (hs : List.Forall₂ List.Sublist ls' ls) :
    IsBranch k r η ls' := by
  refine ⟨h.1.sublist hs, fun g hg => h.2 g ?_⟩
  clear h
  induction hs with
  | nil => simp at hg
  | cons h1 _ ih =>
    rw [List.flatten_cons, List.mem_append] at hg ⊢
    exact hg.imp (fun h => h1.subset h) ih

/-- Filtering inside each layer keeps a branch product. -/
theorem IsBranch.filter (h : IsBranch k r η ls) (p : Gate (Site L) q → Bool) :
    IsBranch k r η (ls.map (List.filter p)) :=
  h.sublist <| List.forall₂_map_left_iff.mpr <| List.forall₂_same.mpr fun _ _ =>
    List.filter_sublist

/-- Every sublist of the flattened list comes from layerwise sublists. -/
theorem exists_forall₂_sublist {ι : Type*} {l : List ι} {ls : List (List ι)}
    (h : l.Sublist ls.flatten) :
    ∃ ls' : List (List ι), List.Forall₂ List.Sublist ls' ls ∧ ls'.flatten = l := by
  induction ls generalizing l with
  | nil => exact ⟨[], .nil, (List.sublist_nil.mp h).symm⟩
  | cons m ls ih =>
    obtain ⟨l₁, l₂, rfl, h1, h2⟩ := List.sublist_append_iff.mp (List.flatten_cons ▸ h)
    obtain ⟨ls', h3, rfl⟩ := ih h2
    exact ⟨l₁ :: ls', .cons h1 h3, rfl⟩

/-- A sublist of a layered list, in the inherited order, is layered. -/
theorem Layered.exists_of_sublist (h : Layered k r ls) {l : List (Gate (Site L) q)}
    (hl : l.Sublist ls.flatten) : ∃ ls', Layered k r ls' ∧ ls'.flatten = l := by
  obtain ⟨ls', h1, h2⟩ := exists_forall₂_sublist hl
  exact ⟨ls', h.sublist h1, h2⟩

theorem IsBranch.exists_of_sublist (h : IsBranch k r η ls) {l : List (Gate (Site L) q)}
    (hl : l.Sublist ls.flatten) : ∃ ls', IsBranch k r η ls' ∧ ls'.flatten = l := by
  obtain ⟨ls', h1, h2⟩ := exists_forall₂_sublist hl
  exact ⟨ls', h.sublist h1, h2⟩

end LayeredLists

/-! ### 3. Cones -/

section Reach
variable {V ι : Type*} [DecidableEq V] {S : ι → Finset V} {D D' : ι → Prop} [DecidablePred D]
  [DecidablePred D'] {l l' : List ι} {i : ι} {Z Z' : Finset V}

/-- Read a list of positions from the first one. A position is included if it is marked by `D`, or
if its support meets `Z` or the support of a position included before. With no marks this is `hit`,
and `Z ∪ suppUnion S (reached S D l Z)` is `cone`. -/
def reached (S : ι → Finset V) (D : ι → Prop) [DecidablePred D] : List ι → Finset V → List ι
  | [], _ => []
  | i :: l, Z => if D i ∨ ¬ Disjoint (S i) Z then i :: reached S D l (Z ∪ S i) else reached S D l Z

/-- The positions left out by `reached`, in their order. -/
def unreached (S : ι → Finset V) (D : ι → Prop) [DecidablePred D] : List ι → Finset V → List ι
  | [], _ => []
  | i :: l, Z =>
    if D i ∨ ¬ Disjoint (S i) Z then unreached S D l (Z ∪ S i) else i :: unreached S D l Z

@[simp] theorem reached_nil : reached S D [] Z = [] := rfl

@[simp] theorem unreached_nil : unreached S D [] Z = [] := rfl

theorem reached_cons_of_pos (h : D i ∨ ¬ Disjoint (S i) Z) :
    reached S D (i :: l) Z = i :: reached S D l (Z ∪ S i) := if_pos h

theorem reached_cons_of_neg (h : ¬ (D i ∨ ¬ Disjoint (S i) Z)) :
    reached S D (i :: l) Z = reached S D l Z := if_neg h

theorem unreached_cons_of_pos (h : D i ∨ ¬ Disjoint (S i) Z) :
    unreached S D (i :: l) Z = unreached S D l (Z ∪ S i) := if_pos h

theorem unreached_cons_of_neg (h : ¬ (D i ∨ ¬ Disjoint (S i) Z)) :
    unreached S D (i :: l) Z = i :: unreached S D l Z := if_neg h

theorem reached_sublist (S : ι → Finset V) (D : ι → Prop) [DecidablePred D] (l : List ι)
    (Z : Finset V) : (reached S D l Z).Sublist l := by
  induction l generalizing Z with
  | nil => simp
  | cons i l ih =>
    by_cases h : D i ∨ ¬ Disjoint (S i) Z
    · rw [reached_cons_of_pos h]; exact (ih _).cons₂ i
    · rw [reached_cons_of_neg h]; exact (ih _).cons i

theorem unreached_sublist (S : ι → Finset V) (D : ι → Prop) [DecidablePred D] (l : List ι)
    (Z : Finset V) : (unreached S D l Z).Sublist l := by
  induction l generalizing Z with
  | nil => simp
  | cons i l ih =>
    by_cases h : D i ∨ ¬ Disjoint (S i) Z
    · rw [unreached_cons_of_pos h]; exact (ih _).cons i
    · rw [unreached_cons_of_neg h]; exact (ih _).cons₂ i

theorem unreached_append_reached_perm (S : ι → Finset V) (D : ι → Prop) [DecidablePred D]
    (l : List ι) (Z : Finset V) : (unreached S D l Z ++ reached S D l Z).Perm l := by
  induction l generalizing Z with
  | nil => simp
  | cons i l ih =>
    by_cases h : D i ∨ ¬ Disjoint (S i) Z
    · rw [reached_cons_of_pos h, unreached_cons_of_pos h]
      exact List.perm_middle.trans ((ih _).cons i)
    · rw [reached_cons_of_neg h, unreached_cons_of_neg h]
      exact (ih _).cons i

/-- A position is left out only if it is unmarked and its support misses `Z`. -/
theorem of_mem_unreached (h : i ∈ unreached S D l Z) : ¬ D i ∧ Disjoint (S i) Z := by
  induction l generalizing Z with
  | nil => simp at h
  | cons j l ih =>
    by_cases hj : D j ∨ ¬ Disjoint (S j) Z
    · rw [unreached_cons_of_pos hj] at h
      exact ⟨(ih h).1, disjoint_of_subset_right subset_union_left (ih h).2⟩
    · rw [unreached_cons_of_neg hj] at h
      rcases List.mem_cons.mp h with rfl | h
      · push Not at hj; exact hj
      · exact ih h

/-- Marked positions are included. -/
theorem mem_reached_of_mem (hi : i ∈ l) (h : D i) : i ∈ reached S D l Z := by
  rcases List.mem_append.mp ((unreached_append_reached_perm S D l Z).mem_iff.mpr hi) with h1 | h1
  exacts [absurd h (of_mem_unreached h1).1, h1]

/-- Positions whose support meets `Z` are included. -/
theorem mem_reached_of_not_disjoint (hi : i ∈ l) (h : ¬ Disjoint (S i) Z) :
    i ∈ reached S D l Z := by
  rcases List.mem_append.mp ((unreached_append_reached_perm S D l Z).mem_iff.mpr hi) with h1 | h1
  exacts [absurd (of_mem_unreached h1).2 h, h1]

theorem reached_append (S : ι → Finset V) (D : ι → Prop) [DecidablePred D] (l₁ l₂ : List ι)
    (Z : Finset V) : reached S D (l₁ ++ l₂) Z =
      reached S D l₁ Z ++ reached S D l₂ (Z ∪ suppUnion S (reached S D l₁ Z)) := by
  induction l₁ generalizing Z with
  | nil => simp
  | cons i l ih =>
    by_cases h : D i ∨ ¬ Disjoint (S i) Z
    · rw [List.cons_append, reached_cons_of_pos h, reached_cons_of_pos h, ih, List.cons_append,
        suppUnion_cons, union_assoc]
    · rw [List.cons_append, reached_cons_of_neg h, reached_cons_of_neg h, ih]

theorem unreached_append (S : ι → Finset V) (D : ι → Prop) [DecidablePred D] (l₁ l₂ : List ι)
    (Z : Finset V) : unreached S D (l₁ ++ l₂) Z =
      unreached S D l₁ Z ++ unreached S D l₂ (Z ∪ suppUnion S (reached S D l₁ Z)) := by
  induction l₁ generalizing Z with
  | nil => simp
  | cons i l ih =>
    by_cases h : D i ∨ ¬ Disjoint (S i) Z
    · rw [List.cons_append, reached_cons_of_pos h, unreached_cons_of_pos h,
        unreached_cons_of_pos h, ih, suppUnion_cons, union_assoc]
    · rw [List.cons_append, reached_cons_of_neg h, unreached_cons_of_neg h,
        unreached_cons_of_neg h, ih, List.cons_append]

/-- Enlarging the list, the start, the supports and the marks enlarges the list of included
positions. -/
theorem reached_sublist_reached {S' : ι → Finset V} (hl : l.Sublist l') (hZ : Z ⊆ Z')
    (hS : ∀ i ∈ l, S i ⊆ S' i) (hD : ∀ i ∈ l, D i → D' i) :
    (reached S D l Z).Sublist (reached S' D' l' Z') := by
  induction hl generalizing Z Z' with
  | slnil => simp
  | @cons l l' i _ ih =>
    by_cases h : D' i ∨ ¬ Disjoint (S' i) Z'
    · rw [reached_cons_of_pos h]
      exact (ih (hZ.trans subset_union_left) hS hD).cons i
    · rw [reached_cons_of_neg h]; exact ih hZ hS hD
  | @cons₂ l l' i _ ih =>
    have hS1 := fun j hj => hS j (List.mem_cons_of_mem i hj)
    have hD1 := fun j hj => hD j (List.mem_cons_of_mem i hj)
    have hi := hS i List.mem_cons_self
    by_cases h : D i ∨ ¬ Disjoint (S i) Z
    · have h' : D' i ∨ ¬ Disjoint (S' i) Z' := h.imp (hD i List.mem_cons_self) fun h h' =>
        h (disjoint_of_subset_left hi (disjoint_of_subset_right hZ h'))
      rw [reached_cons_of_pos h, reached_cons_of_pos h']
      exact (ih (union_subset_union hZ hi) hS1 hD1).cons₂ i
    · rw [reached_cons_of_neg h]
      by_cases h' : D' i ∨ ¬ Disjoint (S' i) Z'
      · rw [reached_cons_of_pos h']
        exact (ih (hZ.trans subset_union_left) hS1 hD1).cons i
      · rw [reached_cons_of_neg h']; exact ih hZ hS1 hD1

theorem reached_mono (hZ : Z ⊆ Z') : (reached S D l Z).Sublist (reached S D l Z') :=
  reached_sublist_reached (List.Sublist.refl l) hZ (fun _ _ => Subset.rfl) fun _ _ => id

theorem suppUnion_reached_subset {S' : ι → Finset V} (hl : l.Sublist l') (hZ : Z ⊆ Z')
    (hS : ∀ i ∈ l, S i ⊆ S' i) (hD : ∀ i ∈ l, D i → D' i) :
    Z ∪ suppUnion S (reached S D l Z) ⊆ Z' ∪ suppUnion S' (reached S' D' l' Z') := by
  refine union_subset_union hZ (suppUnion_subset_iff.mpr fun i hi => ?_)
  exact (hS i ((reached_sublist S D l Z).subset hi)).trans
    (subset_suppUnion ((reached_sublist_reached hl hZ hS hD).subset hi))

/-- The included positions are marked, or meet any region that contains everything reached. -/
theorem reached_sublist_filter {W : Finset V}
    (hW : Z ∪ suppUnion S (reached S D l Z) ⊆ W) :
    (reached S D l Z).Sublist (l.filter fun i => D i ∨ ¬ Disjoint (S i) W) := by
  have h1 : ∀ i ∈ reached S D l Z, D i ∨ ¬ Disjoint (S i) W := by
    induction l generalizing Z with
    | nil => simp
    | cons j l ih =>
      by_cases h : D j ∨ ¬ Disjoint (S j) Z
      · rw [reached_cons_of_pos h] at hW ⊢
        rw [suppUnion_cons, ← union_assoc] at hW
        intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · exact h.imp_right fun h h' => h (disjoint_of_subset_right
            ((subset_union_left.trans subset_union_left).trans hW) h')
        · exact ih hW i hi
      · rw [reached_cons_of_neg h] at hW ⊢
        exact ih hW
  have h2 := (reached_sublist S D l Z).filter fun i => D i ∨ ¬ Disjoint (S i) W
  rwa [List.filter_eq_self.mpr fun i hi => by simpa using h1 i hi] at h2

/-- The total cost of the included positions, layer by layer. Each layer contributes the marked
positions and those that meet the region reached. -/
theorem sum_reached_flatten_le {ls : List (List ι)} {W : Finset V} {c : ι → ℝ} {K : List ι → ℝ}
    (hW : Z ∪ suppUnion S (reached S D ls.flatten Z) ⊆ W) (hc : ∀ i ∈ ls.flatten, 0 ≤ c i)
    (hK : ∀ l ∈ ls, ((l.filter fun i => D i ∨ ¬ Disjoint (S i) W).map c).sum ≤ K l) :
    ((reached S D ls.flatten Z).map c).sum ≤ (ls.map K).sum := by
  refine (((reached_sublist_filter hW).map c).sum_le_sum fun x hx => ?_).trans ?_
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact hc i (List.mem_filter.mp hi).1
  · rw [List.filter_flatten, List.map_flatten, List.sum_flatten, List.map_map, List.map_map]
    exact List.sum_le_sum hK

/-- `reached` depends on the supports and marks of the positions of the list only. -/
theorem reached_congr {S' : ι → Finset V} (hS : ∀ i ∈ l, S i = S' i) (hD : ∀ i ∈ l, D i ↔ D' i) :
    reached S D l Z = reached S' D' l Z := by
  induction l generalizing Z with
  | nil => rfl
  | cons i l ih =>
    have ih := fun Z => ih (Z := Z) (fun j hj => hS j (List.mem_cons_of_mem i hj))
      fun j hj => hD j (List.mem_cons_of_mem i hj)
    have h1 := hS i List.mem_cons_self
    have h2 := hD i List.mem_cons_self
    simp only [reached, h1, h2, ih]

theorem reached_map {κ : Type*} (f : κ → ι) (l : List κ) (Z : Finset V) :
    reached S D (l.map f) Z = (reached (fun k => S (f k)) (fun k => D (f k)) l Z).map f := by
  induction l generalizing Z with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, reached, ih]
    split_ifs <;> rfl

theorem unreached_map {κ : Type*} (f : κ → ι) (l : List κ) (Z : Finset V) :
    unreached S D (l.map f) Z = (unreached (fun k => S (f k)) (fun k => D (f k)) l Z).map f := by
  induction l generalizing Z with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, unreached, ih]
    split_ifs <;> rfl

/-- In a layer with disjoint supports only the start and the marks matter. -/
theorem reached_eq_filter (h : l.Pairwise fun i j => Disjoint (S i) (S j)) (Z : Finset V) :
    reached S D l Z = l.filter fun i => D i ∨ ¬ Disjoint (S i) Z := by
  induction l generalizing Z with
  | nil => rfl
  | cons i l ih =>
    rw [List.pairwise_cons] at h
    have h1 : ∀ j ∈ l, (Disjoint (S j) (Z ∪ S i) ↔ Disjoint (S j) Z) := fun j hj => by
      rw [disjoint_union_right]
      exact and_iff_left (h.1 j hj).symm
    by_cases hi : D i ∨ ¬ Disjoint (S i) Z
    · rw [reached_cons_of_pos hi, List.filter_cons_of_pos (by simpa using hi), ih h.2]
      exact congrArg _ (List.filter_congr fun j hj => by simp only [h1 j hj])
    · rw [reached_cons_of_neg hi, List.filter_cons_of_neg (by simpa using hi), ih h.2]

/-- Disjoint sets that all meet `Z` are at most `#Z` many. -/
theorem length_le_card_of_pairwise_disjoint (h : l.Pairwise fun i j => Disjoint (S i) (S j))
    (hZ : ∀ i ∈ l, ¬ Disjoint (S i) Z) : l.length ≤ #Z := by
  induction l generalizing Z with
  | nil => simp
  | cons i l ih =>
    rw [List.pairwise_cons] at h
    obtain ⟨x, hx, hxZ⟩ := Finset.not_disjoint_iff.mp (hZ i List.mem_cons_self)
    have h1 : l.length ≤ #(Z \ S i) := ih h.2 fun j hj hd => by
      obtain ⟨y, hy, hyZ⟩ := Finset.not_disjoint_iff.mp (hZ j (List.mem_cons_of_mem i hj))
      exact Finset.disjoint_left.mp hd hy
        (mem_sdiff.mpr ⟨hyZ, Finset.disjoint_right.mp (h.1 j hj) hy⟩)
    have h2 : #(Z \ S i) < #Z := card_lt_card
      ⟨sdiff_subset, fun h' => (mem_sdiff.mp (h' hxZ)).2 hx⟩
    exact Nat.succ_le_of_lt (h1.trans_lt h2)

/-- The number of included positions, for a list of disjoint layers. -/
theorem length_reached_flatten_le {ls : List (List ι)}
    (h : ∀ l ∈ ls, l.Pairwise fun i j => Disjoint (S i) (S j)) (Z : Finset V) :
    (reached S D ls.flatten Z).length ≤ (ls.flatten.filter fun i => D i).length +
      ls.length * #(Z ∪ suppUnion S (reached S D ls.flatten Z)) := by
  induction ls generalizing Z with
  | nil => simp
  | cons l ls ih =>
    have ih := ih (fun m hm => h m (List.mem_cons_of_mem l hm)) (Z ∪ suppUnion S (reached S D l Z))
    have h1 : (reached S D l Z).length ≤ (l.filter fun i => D i).length + #Z := by
      have h2 := h l List.mem_cons_self
      rw [reached_eq_filter h2, ← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
      have h3 : (l.filter fun i => ¬ Disjoint (S i) Z).length ≤ #Z :=
        length_le_card_of_pairwise_disjoint (h2.sublist List.filter_sublist) fun i hi => by
          simpa using (List.mem_filter.mp hi).2
      rw [← List.countP_eq_length_filter] at h3
      refine le_trans ?_ (add_le_add_right h3 _)
      clear h3 h2 ih h
      induction l with
      | nil => simp
      | cons i l ih =>
        rw [List.countP_cons, List.countP_cons, List.countP_cons]
        by_cases h4 : D i <;> by_cases h5 : Disjoint (S i) Z <;> simp [h4, h5] at ih ⊢ <;> omega
    rw [List.flatten_cons, reached_append, List.length_append, List.filter_append,
      List.length_append, suppUnion_append, ← union_assoc, List.length_cons, add_mul, one_mul]
    have h2 : #Z ≤ #(Z ∪ suppUnion S (reached S D l Z) ∪
        suppUnion S (reached S D ls.flatten (Z ∪ suppUnion S (reached S D l Z)))) :=
      card_le_card (subset_union_left.trans subset_union_left)
    omega

/-- The same as `reached`, but reading the list from its last position. -/
def reachedRev (S : ι → Finset V) (D : ι → Prop) [DecidablePred D] (l : List ι) (Z : Finset V) :
    List ι := (reached S D l.reverse Z).reverse

/-- The positions left out by `reachedRev`, in their order. -/
def unreachedRev (S : ι → Finset V) (D : ι → Prop) [DecidablePred D] (l : List ι) (Z : Finset V) :
    List ι := (unreached S D l.reverse Z).reverse

@[simp] theorem reachedRev_nil : reachedRev S D [] Z = [] := rfl

@[simp] theorem unreachedRev_nil : unreachedRev S D [] Z = [] := rfl

/-- The recursion for `reachedRev`: the first position is read last. -/
theorem reachedRev_cons (S : ι → Finset V) (D : ι → Prop) [DecidablePred D] (i : ι) (l : List ι)
    (Z : Finset V) : reachedRev S D (i :: l) Z =
      if D i ∨ ¬ Disjoint (S i) (Z ∪ suppUnion S (reachedRev S D l Z)) then
        i :: reachedRev S D l Z else reachedRev S D l Z := by
  rw [reachedRev, List.reverse_cons, reached_append, List.reverse_append, reachedRev,
    suppUnion_reverse]
  split_ifs with h
  · rw [reached_cons_of_pos h]; simp
  · rw [reached_cons_of_neg h]; simp

theorem unreachedRev_cons (S : ι → Finset V) (D : ι → Prop) [DecidablePred D] (i : ι) (l : List ι)
    (Z : Finset V) : unreachedRev S D (i :: l) Z =
      if D i ∨ ¬ Disjoint (S i) (Z ∪ suppUnion S (reachedRev S D l Z)) then
        unreachedRev S D l Z else i :: unreachedRev S D l Z := by
  rw [unreachedRev, List.reverse_cons, unreached_append, List.reverse_append, reachedRev,
    suppUnion_reverse]
  split_ifs with h
  · rw [unreached_cons_of_pos h]; simp [unreachedRev]
  · rw [unreached_cons_of_neg h]; simp [unreachedRev]

theorem reachedRev_sublist (S : ι → Finset V) (D : ι → Prop) [DecidablePred D] (l : List ι)
    (Z : Finset V) : (reachedRev S D l Z).Sublist l := by
  simpa [reachedRev] using (reached_sublist S D l.reverse Z).reverse

theorem unreachedRev_sublist (S : ι → Finset V) (D : ι → Prop) [DecidablePred D] (l : List ι)
    (Z : Finset V) : (unreachedRev S D l Z).Sublist l := by
  simpa [unreachedRev] using (unreached_sublist S D l.reverse Z).reverse

theorem of_mem_unreachedRev (h : i ∈ unreachedRev S D l Z) : ¬ D i ∧ Disjoint (S i) Z :=
  of_mem_unreached (List.mem_reverse.mp h)

theorem mem_reachedRev_of_mem (hi : i ∈ l) (h : D i) : i ∈ reachedRev S D l Z :=
  List.mem_reverse.mpr (mem_reached_of_mem (List.mem_reverse.mpr hi) h)

theorem mem_reachedRev_of_not_disjoint (hi : i ∈ l) (h : ¬ Disjoint (S i) Z) :
    i ∈ reachedRev S D l Z :=
  List.mem_reverse.mpr (mem_reached_of_not_disjoint (List.mem_reverse.mpr hi) h)

theorem reachedRev_sublist_reachedRev {S' : ι → Finset V} (hl : l.Sublist l') (hZ : Z ⊆ Z')
    (hS : ∀ i ∈ l, S i ⊆ S' i) (hD : ∀ i ∈ l, D i → D' i) :
    (reachedRev S D l Z).Sublist (reachedRev S' D' l' Z') :=
  (reached_sublist_reached hl.reverse hZ (fun i hi => hS i (List.mem_reverse.mp hi))
    fun i hi => hD i (List.mem_reverse.mp hi)).reverse

theorem reachedRev_append (S : ι → Finset V) (D : ι → Prop) [DecidablePred D] (l₁ l₂ : List ι)
    (Z : Finset V) : reachedRev S D (l₁ ++ l₂) Z =
      reachedRev S D l₁ (Z ∪ suppUnion S (reachedRev S D l₂ Z)) ++ reachedRev S D l₂ Z := by
  simp [reachedRev, reached_append]

end Reach

/-! #### Cancellation outside a cone -/

section Cancel
variable {S : ι → Finset V} {D : ι → Prop} [DecidablePred D] {G G' : ι → Gate V q} {l : List ι}
  {Z : Finset V} {A : Op V q} {g h : Gate V q}

/-- Two gates with the same matrix have the same inverse. -/
theorem Gate.inv_eq_of_op_eq (h1 : g.op = h.op) : g.inv = h.inv := by
  calc g.inv = g.inv * (h.op * h.inv) := by rw [h.op_inv, mul_one]
    _ = h.inv := by rw [← h1, ← mul_assoc, g.inv_op, one_mul]

theorem Gate.op_eq_iff_inv_eq : g.op = h.op ↔ g.inv = h.inv :=
  ⟨Gate.inv_eq_of_op_eq, fun h1 => Gate.inv_eq_of_op_eq (g := g.symm) (h := h.symm) h1⟩

theorem gprod_map_congr (h : ∀ i ∈ l, (G i).op = (G' i).op) :
    gprod (l.map G) = gprod (l.map G') := by
  rw [gprod, gprod, List.map_map, List.map_map]
  exact congrArg List.prod (List.map_congr_left h)

theorem ginv_map_congr (h : ∀ i ∈ l, (G i).op = (G' i).op) :
    ginv (l.map G) = ginv (l.map G') := ginv_congr (gprod_map_congr h)

/-- **Moving the gates outside a cone to the left.** The gates left out by `reached` commute with
the included gates before them. -/
theorem gprod_eq_unreached_mul_reached (D : ι → Prop) [DecidablePred D]
    (hS : ∀ i ∈ l, (G i).supp ⊆ S i) (Z : Finset V) :
    gprod (l.map G) = gprod ((unreached S D l Z).map G) * gprod ((reached S D l Z).map G) := by
  induction l generalizing Z with
  | nil => simp
  | cons i l ih =>
    have ih := ih (fun j hj => hS j (List.mem_cons_of_mem i hj))
    have hi := hS i List.mem_cons_self
    by_cases h : D i ∨ ¬ Disjoint (S i) Z
    · have hc : Commute (G i).op (gprod ((unreached S D l (Z ∪ S i)).map G)) :=
        commute_gprod_of_disjoint (G i).supp_op fun g hg => by
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
          exact disjoint_of_subset_left
            (hS j (List.mem_cons_of_mem i ((unreached_sublist S D l _).subset hj)))
            (disjoint_of_subset_right (hi.trans subset_union_right) (of_mem_unreached hj).2)
      rw [reached_cons_of_pos h, unreached_cons_of_pos h, List.map_cons, List.map_cons, gprod_cons,
        gprod_cons, ih (Z ∪ S i), ← mul_assoc, hc.eq, mul_assoc]
    · rw [reached_cons_of_neg h, unreached_cons_of_neg h, List.map_cons, List.map_cons, gprod_cons,
        gprod_cons, ih Z, mul_assoc]

theorem ginv_eq_reached_mul_unreached (D : ι → Prop) [DecidablePred D]
    (hS : ∀ i ∈ l, (G i).supp ⊆ S i) (Z : Finset V) :
    ginv (l.map G) = ginv ((reached S D l Z).map G) * ginv ((unreached S D l Z).map G) := by
  rw [← ginv_append]
  exact ginv_congr ((gprod_eq_unreached_mul_reached D hS Z).trans (gprod_append _ _).symm)

/-- **Moving the gates outside a cone to the right**, for a list read from the last gate. -/
theorem gprod_eq_reachedRev_mul_unreachedRev (D : ι → Prop) [DecidablePred D]
    (hS : ∀ i ∈ l, (G i).supp ⊆ S i) (Z : Finset V) : gprod (l.map G) =
      gprod ((reachedRev S D l Z).map G) * gprod ((unreachedRev S D l Z).map G) := by
  have h := ginv_eq_reached_mul_unreached (S := S) D (G := fun i => (G i).symm) (l := l.reverse)
    (fun i hi => hS i (List.mem_reverse.mp hi)) Z
  rwa [ginv_map_symm, ginv_map_symm, ginv_map_symm, List.reverse_reverse] at h

theorem ginv_eq_unreachedRev_mul_reachedRev (D : ι → Prop) [DecidablePred D]
    (hS : ∀ i ∈ l, (G i).supp ⊆ S i) (Z : Finset V) :
    ginv (l.map G) = ginv ((unreachedRev S D l Z).map G) * ginv ((reachedRev S D l Z).map G) := by
  rw [← ginv_append]
  exact ginv_congr ((gprod_eq_reachedRev_mul_unreachedRev D hS Z).trans (gprod_append _ _).symm)

/-- **Cancellation outside a cone**, for two lists of gates that differ at the marked positions
only. The case without marks is `conj_eq_hit`, and `A = 1`, `Z = ∅` is `ratio_eq_right`. -/
theorem conj_eq_reached (hA : SupportedOn Z A) (hS : ∀ i ∈ l, (G i).supp ⊆ S i)
    (hS' : ∀ i ∈ l, (G' i).supp ⊆ S i) (h : ∀ i ∈ l, ¬ D i → (G i).op = (G' i).op) :
    ginv (l.map G) * A * gprod (l.map G') =
      ginv ((reached S D l Z).map G) * A * gprod ((reached S D l Z).map G') := by
  have hl : ∀ i ∈ unreached S D l Z, i ∈ l := fun i hi => (unreached_sublist S D l Z).subset hi
  have h1 : gprod ((unreached S D l Z).map G') = gprod ((unreached S D l Z).map G) :=
    gprod_map_congr fun i hi => (h i (hl i hi) (of_mem_unreached hi).1).symm
  have h2 : ginv ((unreached S D l Z).map G) * A * gprod ((unreached S D l Z).map G) = A :=
    conj_eq_self_of_disjoint hA fun g hg => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
      exact disjoint_of_subset_left (hS i (hl i hi)) (of_mem_unreached hi).2
  calc ginv (l.map G) * A * gprod (l.map G')
      = ginv ((reached S D l Z).map G) *
          (ginv ((unreached S D l Z).map G) * A * gprod ((unreached S D l Z).map G)) *
            gprod ((reached S D l Z).map G') := by
        rw [ginv_eq_reached_mul_unreached D hS Z, gprod_eq_unreached_mul_reached D hS' Z, h1]
        simp only [mul_assoc]
    _ = _ := by rw [h2]

/-- The same for lists read from the last gate. -/
theorem conj_eq_reachedRev (hA : SupportedOn Z A) (hS : ∀ i ∈ l, (G i).supp ⊆ S i)
    (hS' : ∀ i ∈ l, (G' i).supp ⊆ S i) (h : ∀ i ∈ l, ¬ D i → (G i).op = (G' i).op) :
    gprod (l.map G') * A * ginv (l.map G) =
      gprod ((reachedRev S D l Z).map G') * A * ginv ((reachedRev S D l Z).map G) := by
  have h1 := conj_eq_reached (S := S) (D := D) (G := fun i => (G' i).symm)
    (G' := fun i => (G i).symm) (l := l.reverse) hA
    (fun i hi => hS' i (List.mem_reverse.mp hi)) (fun i hi => hS i (List.mem_reverse.mp hi))
    fun i hi hD => (Gate.inv_eq_of_op_eq (h i (List.mem_reverse.mp hi) hD)).symm
  rwa [ginv_map_symm, ginv_map_symm, gprod_map_symm, gprod_map_symm, List.reverse_reverse] at h1

theorem supportedOn_conj_reached (hA : SupportedOn Z A) (hS : ∀ i ∈ l, (G i).supp ⊆ S i)
    (hS' : ∀ i ∈ l, (G' i).supp ⊆ S i) (h : ∀ i ∈ l, ¬ D i → (G i).op = (G' i).op) :
    SupportedOn (Z ∪ suppUnion S (reached S D l Z))
      (ginv (l.map G) * A * gprod (l.map G')) := by
  have h1 : ∀ i ∈ reached S D l Z, S i ⊆ Z ∪ suppUnion S (reached S D l Z) := fun i hi =>
    (subset_suppUnion hi).trans subset_union_right
  rw [conj_eq_reached (D := D) hA hS hS' h]
  refine ((supportedOn_ginv fun g hg => ?_).mul (hA.mono subset_union_left)).mul
    (supportedOn_gprod fun g hg => ?_) <;>
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    first
      | exact (hS i ((reached_sublist S D l Z).subset hi)).trans (h1 i hi)
      | exact (hS' i ((reached_sublist S D l Z).subset hi)).trans (h1 i hi)

theorem supportedOn_conj_reachedRev (hA : SupportedOn Z A) (hS : ∀ i ∈ l, (G i).supp ⊆ S i)
    (hS' : ∀ i ∈ l, (G' i).supp ⊆ S i) (h : ∀ i ∈ l, ¬ D i → (G i).op = (G' i).op) :
    SupportedOn (Z ∪ suppUnion S (reachedRev S D l Z))
      (gprod (l.map G') * A * ginv (l.map G)) := by
  have h1 := supportedOn_conj_reached (S := S) (D := D) (G := fun i => (G' i).symm)
    (G' := fun i => (G i).symm) (l := l.reverse) hA
    (fun i hi => hS' i (List.mem_reverse.mp hi)) (fun i hi => hS i (List.mem_reverse.mp hi))
    fun i hi hD => (Gate.inv_eq_of_op_eq (h i (List.mem_reverse.mp hi) hD)).symm
  rwa [ginv_map_symm, gprod_map_symm, List.reverse_reverse, ← suppUnion_reverse] at h1

end Cancel

/-! #### `hit` and `cone` -/

section Cone
variable {g : Gate V q} {l l' l₁ l₂ : List (Gate V q)} {Z Z' : Finset V} {A : Op V q}

@[simp] theorem hit_nil : hit ([] : List (Gate V q)) Z = [] := rfl

@[simp] theorem cone_nil : cone ([] : List (Gate V q)) Z = Z := rfl

theorem hit_cons_of_disjoint (h : Disjoint g.supp Z) : hit (g :: l) Z = hit l Z := if_pos h

theorem hit_cons_of_not_disjoint (h : ¬ Disjoint g.supp Z) :
    hit (g :: l) Z = g :: hit l (Z ∪ g.supp) := if_neg h

theorem cone_cons_of_disjoint (h : Disjoint g.supp Z) : cone (g :: l) Z = cone l Z := if_pos h

theorem cone_cons_of_not_disjoint (h : ¬ Disjoint g.supp Z) :
    cone (g :: l) Z = cone l (Z ∪ g.supp) := if_neg h

/-- `hit` is `reached` without marked positions. -/
theorem hit_eq_reached (l : List (Gate V q)) (Z : Finset V) :
    hit l Z = reached Gate.supp (fun _ => False) l Z := by
  induction l generalizing Z with
  | nil => rfl
  | cons g l ih =>
    by_cases h : Disjoint g.supp Z
    · rw [hit_cons_of_disjoint h, reached_cons_of_neg (by simpa using h), ih]
    · rw [hit_cons_of_not_disjoint h, reached_cons_of_pos (Or.inr h), ih]

theorem hit_map (G : ι → Gate V q) (l : List ι) (Z : Finset V) :
    hit (l.map G) Z = (reached (fun i => (G i).supp) (fun _ => False) l Z).map G := by
  rw [hit_eq_reached, reached_map]

/-- The cone is the start together with the supports of the gates that were hit. -/
theorem cone_eq_union (l : List (Gate V q)) (Z : Finset V) :
    cone l Z = Z ∪ suppUnion Gate.supp (hit l Z) := by
  induction l generalizing Z with
  | nil => simp
  | cons g l ih =>
    by_cases h : Disjoint g.supp Z
    · rw [hit_cons_of_disjoint h, cone_cons_of_disjoint h, ih]
    · rw [hit_cons_of_not_disjoint h, cone_cons_of_not_disjoint h, ih, suppUnion_cons, union_assoc]

theorem cone_map (G : ι → Gate V q) (l : List ι) (Z : Finset V) :
    cone (l.map G) Z = Z ∪ suppUnion (fun i => (G i).supp)
      (reached (fun i => (G i).supp) (fun _ => False) l Z) := by
  rw [cone_eq_union, hit_map, suppUnion_map]

/-- **Conjugation and cones.** Only the gates in the cone of `Z` act on an operator on `Z`. -/
theorem conj_eq_hit (l : List (Gate V q)) (hA : SupportedOn Z A) :
    ginv l * A * gprod l = ginv (hit l Z) * A * gprod (hit l Z) := by
  have h := conj_eq_reached (S := Gate.supp) (D := fun _ => False) (G := id) (G' := id) (l := l) hA
    (fun _ _ => Subset.rfl) (fun _ _ => Subset.rfl) fun _ _ _ => rfl
  simpa only [List.map_id, ← hit_eq_reached] using h

theorem supportedOn_conj (l : List (Gate V q)) (hA : SupportedOn Z A) :
    SupportedOn (cone l Z) (ginv l * A * gprod l) := by
  have h := supportedOn_conj_reached (S := Gate.supp) (D := fun _ => False) (G := id) (G' := id)
    (l := l) hA (fun _ _ => Subset.rfl) (fun _ _ => Subset.rfl) fun _ _ _ => rfl
  simpa only [List.map_id, ← hit_eq_reached, ← cone_eq_union] using h

/-- The same for `(gprod l) A (gprod l)⁻¹`, where the list is read from its last gate. -/
theorem conj_eq_hit_reverse (l : List (Gate V q)) (hA : SupportedOn Z A) :
    gprod l * A * ginv l =
      gprod (hit l.reverse Z).reverse * A * ginv (hit l.reverse Z).reverse := by
  have h := conj_eq_reachedRev (S := Gate.supp) (D := fun _ => False) (G := id) (G' := id) (l := l)
    hA (fun _ _ => Subset.rfl) (fun _ _ => Subset.rfl) fun _ _ _ => rfl
  simpa only [List.map_id, reachedRev, ← hit_eq_reached] using h

theorem supportedOn_conj_reverse (l : List (Gate V q)) (hA : SupportedOn Z A) :
    SupportedOn (cone l.reverse Z) (gprod l * A * ginv l) := by
  have h := supportedOn_conj_reachedRev (S := Gate.supp) (D := fun _ => False) (G := id) (G' := id)
    (l := l) hA (fun _ _ => Subset.rfl) (fun _ _ => Subset.rfl) fun _ _ _ => rfl
  simpa only [List.map_id, reachedRev, suppUnion_reverse, ← hit_eq_reached, ← cone_eq_union] using h

theorem subset_cone (l : List (Gate V q)) (Z : Finset V) : Z ⊆ cone l Z := by
  rw [cone_eq_union]; exact subset_union_left

theorem supp_subset_cone (h : g ∈ hit l Z) : g.supp ⊆ cone l Z := by
  rw [cone_eq_union]; exact (subset_suppUnion h).trans subset_union_right

theorem cone_subset_iff : cone l Z ⊆ Z' ↔ Z ⊆ Z' ∧ ∀ g ∈ hit l Z, g.supp ⊆ Z' := by
  rw [cone_eq_union, union_subset_iff, suppUnion_subset_iff]

theorem hit_sublist (l : List (Gate V q)) (Z : Finset V) : (hit l Z).Sublist l := by
  rw [hit_eq_reached]; exact reached_sublist _ _ _ _

theorem mem_of_mem_hit (h : g ∈ hit l Z) : g ∈ l := (hit_sublist l Z).subset h

theorem mem_hit_of_not_disjoint (hg : g ∈ l) (h : ¬ Disjoint g.supp Z) : g ∈ hit l Z := by
  rw [hit_eq_reached]; exact mem_reached_of_not_disjoint hg h

theorem hit_sublist_hit (hl : l.Sublist l') (hZ : Z ⊆ Z') : (hit l Z).Sublist (hit l' Z') := by
  rw [hit_eq_reached, hit_eq_reached]
  exact reached_sublist_reached hl hZ (fun _ _ => Subset.rfl) fun _ _ => id

theorem cone_subset_cone (hl : l.Sublist l') (hZ : Z ⊆ Z') : cone l Z ⊆ cone l' Z' := by
  rw [cone_eq_union, cone_eq_union]
  exact union_subset_union hZ (suppUnion_mono (hit_sublist_hit hl hZ).subset)

/-- A cone in declared supports that are larger than the supports of the gates. -/
theorem cone_map_subset {S : ι → Finset V} {G : ι → Gate V q} {m : List ι}
    (hS : ∀ i ∈ m, (G i).supp ⊆ S i) (Z : Finset V) :
    cone (m.map G) Z ⊆ Z ∪ suppUnion S (reached S (fun _ => False) m Z) := by
  rw [cone_map]
  exact suppUnion_reached_subset (List.Sublist.refl m) Subset.rfl hS fun _ _ => id

/-- Cones are monotone in the start. -/
theorem cone_mono (hZ : Z ⊆ Z') : cone l Z ⊆ cone l Z' :=
  cone_subset_cone (List.Sublist.refl l) hZ

/-- The cone of a sublist is contained in the cone of the list. -/
theorem cone_sublist (hl : l.Sublist l') : cone l Z ⊆ cone l' Z := cone_subset_cone hl Subset.rfl

theorem hit_append (l₁ l₂ : List (Gate V q)) (Z : Finset V) :
    hit (l₁ ++ l₂) Z = hit l₁ Z ++ hit l₂ (cone l₁ Z) := by
  rw [cone_eq_union, hit_eq_reached, hit_eq_reached, hit_eq_reached, reached_append]

theorem cone_append (l₁ l₂ : List (Gate V q)) (Z : Finset V) :
    cone (l₁ ++ l₂) Z = cone l₂ (cone l₁ Z) := by
  rw [cone_eq_union, hit_append, suppUnion_append, ← union_assoc, ← cone_eq_union l₁,
    ← cone_eq_union l₂]

@[simp] theorem cone_empty (l : List (Gate V q)) : cone l ∅ = ∅ := by
  induction l with
  | nil => rfl
  | cons g l ih => rw [cone_cons_of_disjoint (disjoint_empty_right _), ih]

@[simp] theorem hit_empty (l : List (Gate V q)) : hit l ∅ = [] := by
  induction l with
  | nil => rfl
  | cons g l ih => rw [hit_cons_of_disjoint (disjoint_empty_right _), ih]

/-- The cone of a union is the union of the cones. -/
theorem cone_union (l : List (Gate V q)) (Z Z' : Finset V) :
    cone l (Z ∪ Z') = cone l Z ∪ cone l Z' := by
  induction l generalizing Z Z' with
  | nil => rfl
  | cons g l ih =>
    by_cases h1 : Disjoint g.supp Z <;> by_cases h2 : Disjoint g.supp Z'
    · rw [cone_cons_of_disjoint (disjoint_union_right.mpr ⟨h1, h2⟩), cone_cons_of_disjoint h1,
        cone_cons_of_disjoint h2, ih]
    · rw [cone_cons_of_not_disjoint fun h => h2 (disjoint_union_right.mp h).2,
        cone_cons_of_disjoint h1, cone_cons_of_not_disjoint h2, union_assoc, ih]
    · rw [cone_cons_of_not_disjoint fun h => h1 (disjoint_union_right.mp h).1,
        cone_cons_of_not_disjoint h1, cone_cons_of_disjoint h2, union_right_comm, ih]
    · rw [cone_cons_of_not_disjoint fun h => h1 (disjoint_union_right.mp h).1,
        cone_cons_of_not_disjoint h1, cone_cons_of_not_disjoint h2, ← ih]
      congr 1
      ext x; simp only [mem_union]; tauto

/-- A cone is the union of the cones of the sites of its start. -/
theorem mem_cone {x : V} : x ∈ cone l Z ↔ ∃ y ∈ Z, x ∈ cone l {y} := by
  induction Z using Finset.induction_on with
  | empty => simp
  | insert a s _ ih => rw [insert_eq, cone_union, mem_union, ih]; simp

theorem hit_hit (l : List (Gate V q)) (Z : Finset V) : hit (hit l Z) Z = hit l Z := by
  induction l generalizing Z with
  | nil => rfl
  | cons g l ih =>
    by_cases h : Disjoint g.supp Z
    · rw [hit_cons_of_disjoint h, ih]
    · rw [hit_cons_of_not_disjoint h, hit_cons_of_not_disjoint h, ih]

theorem cone_hit (l : List (Gate V q)) (Z : Finset V) : cone (hit l Z) Z = cone l Z := by
  rw [cone_eq_union, hit_hit, ← cone_eq_union]

/-- `hit` and `cone` depend on the supports of the gates only. -/
theorem hit_map_of_supp_eq (f : Gate V q → Gate V q) (hf : ∀ g, (f g).supp = g.supp)
    (l : List (Gate V q)) (Z : Finset V) : hit (l.map f) Z = (hit l Z).map f := by
  rw [hit_map, hit_eq_reached]; simp only [hf]

theorem cone_map_of_supp_eq (f : Gate V q → Gate V q) (hf : ∀ g, (f g).supp = g.supp)
    (l : List (Gate V q)) (Z : Finset V) : cone (l.map f) Z = cone l Z := by
  rw [cone_eq_union, hit_map_of_supp_eq f hf, suppUnion_map, cone_eq_union]; simp only [hf]

theorem cone_congr (h : l.map Gate.supp = l'.map Gate.supp) : cone l Z = cone l' Z := by
  induction l generalizing l' Z with
  | nil =>
    cases l' with
    | nil => rfl
    | cons g' l' => simp at h
  | cons g l ih =>
    cases l' with
    | nil => simp at h
    | cons g' l' =>
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [cone, h.1, ih h.2]

/-- **Duality of cones.** The cone of `Z` meets `Z'` exactly if the cone of `Z'` in the reversed
list meets `Z`. -/
theorem disjoint_cone_comm (l : List (Gate V q)) (Z Z' : Finset V) :
    Disjoint (cone l Z) Z' ↔ Disjoint Z (cone l.reverse Z') := by
  induction l generalizing Z with
  | nil => rfl
  | cons g l ih =>
    rw [List.reverse_cons, cone_append]
    by_cases h1 : Disjoint g.supp Z <;> by_cases h2 : Disjoint g.supp (cone l.reverse Z')
    · rw [cone_cons_of_disjoint h1, cone_cons_of_disjoint h2, ih]; rfl
    · rw [cone_cons_of_disjoint h1, cone_cons_of_not_disjoint h2, ih, cone_nil,
        disjoint_union_right]
      exact ⟨fun h => ⟨h, h1.symm⟩, fun h => h.1⟩
    · rw [cone_cons_of_not_disjoint h1, cone_cons_of_disjoint h2, ih, cone_nil,
        disjoint_union_left]
      exact ⟨fun h => h.1, fun h => ⟨h, h2⟩⟩
    · rw [cone_cons_of_not_disjoint h1, cone_cons_of_not_disjoint h2, ih, cone_nil,
        disjoint_union_left, disjoint_union_right]
      exact ⟨fun h => absurd h.2 h2, fun h => absurd h.2.symm h1⟩

theorem mem_cone_comm {x y : V} : x ∈ cone l {y} ↔ y ∈ cone l.reverse {x} := by
  have h := disjoint_cone_comm l {y} {x}
  rw [disjoint_singleton_right, disjoint_singleton_left] at h
  exact not_iff_not.mp h

/-- In a disjoint layer the gates that are hit are those that meet the start. -/
theorem DisjointLayer.hit_eq_filter (h : DisjointLayer l) (Z : Finset V) :
    hit l Z = l.filter fun g => ¬ Disjoint g.supp Z := by
  rw [hit_eq_reached, reached_eq_filter h]
  exact List.filter_congr fun g _ => by simp

/-- A disjoint layer has at most `#Z` gates in the cone of `Z`. -/
theorem DisjointLayer.length_hit_le (h : DisjointLayer l) (Z : Finset V) :
    (hit l Z).length ≤ #Z := by
  rw [h.hit_eq_filter]
  exact length_le_card_of_pairwise_disjoint (S := Gate.supp) (h.filter _) fun g hg => by
    simpa using (List.mem_filter.mp hg).2

/-- **Counting gates in a cone.** Each disjoint layer has at most as many gates in the cone as the
cone has sites. -/
theorem length_hit_flatten_le {ls : List (List (Gate V q))} (h : ∀ l ∈ ls, DisjointLayer l)
    (Z : Finset V) : (hit ls.flatten Z).length ≤ ls.length * #(cone ls.flatten Z) := by
  have h1 := length_reached_flatten_le (S := Gate.supp) (D := fun _ => False) h Z
  rwa [← hit_eq_reached, ← cone_eq_union, List.filter_eq_nil_iff.mpr (by simp), List.length_nil,
    zero_add] at h1

/-- The gates in a cone are among the gates that meet any larger region. -/
theorem hit_sublist_filter {W : Finset V} (hW : cone l Z ⊆ W) :
    (hit l Z).Sublist (l.filter fun g => ¬ Disjoint g.supp W) := by
  rw [cone_eq_union, hit_eq_reached] at hW
  rw [hit_eq_reached]
  have h := reached_sublist_filter hW
  rwa [List.filter_congr (q := fun g => ¬ Disjoint g.supp W) fun g _ => by simp] at h

/-- Gates outside the cone of `Z` can be moved to the left, where they miss `Z`. -/
theorem gprod_eq_mul_hit (l : List (Gate V q)) (Z : Finset V) :
    ∃ m : List (Gate V q), m.Sublist l ∧ (∀ g ∈ m, Disjoint g.supp Z) ∧ (m ++ hit l Z).Perm l ∧
      gprod l = gprod m * gprod (hit l Z) := by
  have h := gprod_eq_unreached_mul_reached (S := Gate.supp) (fun _ => False) (G := id) (l := l)
    (fun _ _ => Subset.rfl) Z
  simp only [List.map_id, ← hit_eq_reached] at h
  exact ⟨unreached Gate.supp (fun _ => False) l Z, unreached_sublist _ _ _ _,
    fun g hg => (of_mem_unreached hg).2,
    by rw [hit_eq_reached]; exact unreached_append_reached_perm _ _ _ _, h⟩

/-- Gates outside the cone of `Z` for the reversed list can be moved to the right, where they
miss `Z`. -/
theorem gprod_eq_hit_reverse_mul (l : List (Gate V q)) (Z : Finset V) :
    ∃ m : List (Gate V q), m.Sublist l ∧ (∀ g ∈ m, Disjoint g.supp Z) ∧
      ((hit l.reverse Z).reverse ++ m).Perm l ∧
        gprod l = gprod (hit l.reverse Z).reverse * gprod m := by
  have h := gprod_eq_reachedRev_mul_unreachedRev (S := Gate.supp) (fun _ => False) (G := id)
    (l := l) (fun _ _ => Subset.rfl) Z
  simp only [List.map_id, reachedRev, ← hit_eq_reached] at h
  refine ⟨unreachedRev Gate.supp (fun _ => False) l Z, unreachedRev_sublist _ _ _ _,
    fun g hg => (of_mem_unreachedRev hg).2, ?_, h⟩
  have h1 := unreached_append_reached_perm Gate.supp (fun _ => False) l.reverse Z
  rw [← hit_eq_reached] at h1
  have h2 := (List.reverse_perm _).trans (h1.trans l.reverse_perm)
  rwa [List.reverse_append] at h2

end Cone

/-! ### Neighborhoods on the torus -/

section Nbhd
variable {L : ℕ}

namespace GateCalculus

theorem cyc_eq_zero {a : ZMod L} : cyc a = 0 ↔ a = 0 := by
  rw [cyc, Int.natAbs_eq_zero, ZMod.valMinAbs_eq_zero]

theorem cyc_intCast_le [NeZero L] (w : ℤ) : cyc (w : ZMod L) ≤ w.natAbs :=
  ZMod.natAbs_min_of_le_div_two L _ _ (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)

/-- Every element of the cycle can be reached through a point at a prescribed distance. -/
theorem exists_cyc_split [NeZero L] (a : ZMod L) {r : ℕ} (hr : r ≤ cyc a) :
    ∃ b : ZMod L, cyc b ≤ r ∧ cyc (a - b) ≤ cyc a - r := by
  obtain ⟨w, hw1, hw2⟩ : ∃ w : ℤ, w.natAbs = r ∧ (a.valMinAbs - w).natAbs = cyc a - r := by
    unfold cyc at hr ⊢
    rcases le_total 0 a.valMinAbs with h | h
    · exact ⟨r, by omega, by omega⟩
    · exact ⟨-r, by omega, by omega⟩
  refine ⟨(w : ZMod L), (cyc_intCast_le w).trans_eq hw1, ?_⟩
  have h := cyc_intCast_le (L := L) (a.valMinAbs - w)
  rwa [Int.cast_sub, ZMod.coe_valMinAbs, hw2] at h

theorem dist_eq_zero {x y : Site L} : Site.dist x y = 0 ↔ x = y := by
  rw [Site.dist, Nat.add_eq_zero_iff, cyc_eq_zero, cyc_eq_zero, sub_eq_zero, sub_eq_zero,
    Prod.ext_iff]

/-- Any distance can be split at an intermediate site. -/
theorem exists_dist_split [NeZero L] {x y : Site L} {r s : ℕ} (h : Site.dist x y ≤ r + s) :
    ∃ z, Site.dist x z ≤ r ∧ Site.dist z y ≤ s := by
  obtain ⟨a, ha1, ha2⟩ := exists_cyc_split (x.1 - y.1) (min_le_right r (cyc (x.1 - y.1)))
  obtain ⟨b, hb1, hb2⟩ := exists_cyc_split (x.2 - y.2)
    (min_le_right (r - min r (cyc (x.1 - y.1))) (cyc (x.2 - y.2)))
  refine ⟨(x.1 - a, x.2 - b), ?_, ?_⟩
  · simp only [Site.dist, sub_sub_cancel]
    omega
  · simp only [Site.dist] at h ⊢
    rw [sub_right_comm, sub_right_comm x.2]
    omega

end GateCalculus

open GateCalculus

variable {Z Z' W : Finset (Site L)} {r s d d' : ℕ} {x y : Site L}

namespace GateCalculus

theorem diamLE_mono (h : DiamLE Z d) (hZ : Z' ⊆ Z) (hd : d ≤ d') : DiamLE Z' d' :=
  fun x hx y hy => (h x (hZ hx) y (hZ hy)).trans hd

theorem diamLE_singleton (x : Site L) (d : ℕ) : DiamLE {x} d := by
  intro y hy z hz
  rw [mem_singleton.mp hy, mem_singleton.mp hz, dist_eq_zero.mpr rfl]
  exact Nat.zero_le d

end GateCalculus

/-! #### Neighborhoods -/

variable [NeZero L]

/-- The sites at distance at most `r` from `Z`. -/
def nbhd (Z : Finset (Site L)) (r : ℕ) : Finset (Site L) := {y | ∃ x ∈ Z, Site.dist x y ≤ r}

theorem mem_nbhd : y ∈ nbhd Z r ↔ ∃ x ∈ Z, Site.dist x y ≤ r := by simp [nbhd]

theorem mem_nbhd_singleton : y ∈ nbhd {x} r ↔ Site.dist x y ≤ r := by simp [nbhd]

theorem subset_nbhd (Z : Finset (Site L)) (r : ℕ) : Z ⊆ nbhd Z r := fun x hx =>
  mem_nbhd.mpr ⟨x, hx, (GateCalculus.dist_eq_zero.mpr rfl).trans_le (Nat.zero_le r)⟩

theorem nbhd_mono (hZ : Z ⊆ Z') (hr : r ≤ s) : nbhd Z r ⊆ nbhd Z' s := fun y hy => by
  obtain ⟨x, hx, h⟩ := mem_nbhd.mp hy
  exact mem_nbhd.mpr ⟨x, hZ hx, h.trans hr⟩

theorem nbhd_subset_iff : nbhd Z r ⊆ W ↔ ∀ x ∈ Z, ∀ y, Site.dist x y ≤ r → y ∈ W :=
  ⟨fun h x hx y hy => h (mem_nbhd.mpr ⟨x, hx, hy⟩), fun h y hy => by
    obtain ⟨x, hx, h1⟩ := mem_nbhd.mp hy
    exact h x hx y h1⟩

@[simp] theorem nbhd_empty (r : ℕ) : nbhd (∅ : Finset (Site L)) r = ∅ := by
  ext; simp [mem_nbhd]

@[simp] theorem nbhd_zero (Z : Finset (Site L)) : nbhd Z 0 = Z := by
  ext y; simp [mem_nbhd, GateCalculus.dist_eq_zero]

theorem nbhd_union (Z Z' : Finset (Site L)) (r : ℕ) :
    nbhd (Z ∪ Z') r = nbhd Z r ∪ nbhd Z' r := by
  ext y; simp [mem_nbhd, or_and_right, exists_or]

theorem nbhd_suppUnion (S : ι → Finset (Site L)) (l : List ι) (r : ℕ) :
    nbhd (suppUnion S l) r = suppUnion (fun i => nbhd (S i) r) l := by
  induction l with
  | nil => simp
  | cons i l ih => rw [suppUnion_cons, nbhd_union, ih, suppUnion_cons]

/-- Radii of neighborhoods add. -/
theorem nbhd_nbhd (Z : Finset (Site L)) (r s : ℕ) : nbhd (nbhd Z r) s = nbhd Z (r + s) := by
  ext y
  constructor
  · intro h
    obtain ⟨x, hx, h1⟩ := mem_nbhd.mp h
    obtain ⟨z, hz, h2⟩ := mem_nbhd.mp hx
    exact mem_nbhd.mpr ⟨z, hz, (EvoAux.site_dist_triangle z x y).trans (add_le_add h2 h1)⟩
  · intro h
    obtain ⟨x, hx, h1⟩ := mem_nbhd.mp h
    obtain ⟨z, h2, h3⟩ := exists_dist_split h1
    exact mem_nbhd.mpr ⟨z, mem_nbhd.mpr ⟨x, hx, h2⟩, h3⟩

theorem card_nbhd_singleton_le (x : Site L) (r : ℕ) : #(nbhd {x} r) ≤ (2 * r + 1) ^ 2 := by
  have h1 := card_le_card_of_injOn (s := nbhd {x} r) (t := Icc (-(r : ℤ)) r ×ˢ Icc (-(r : ℤ)) r)
    (fun y => ((x.1 - y.1).valMinAbs, (x.2 - y.2).valMinAbs)) (fun y hy => ?_) ?_
  · refine h1.trans_eq ?_
    rw [card_product, Int.card_Icc, sq]
    congr 1 <;> omega
  · have h2 := mem_nbhd_singleton.mp hy
    unfold Site.dist cyc at h2
    simp only [coe_product, Set.mem_prod, coe_Icc, Set.mem_Icc]
    omega
  · intro y _ z _ hyz
    simp only [Prod.mk.injEq, ZMod.valMinAbs_inj, sub_right_inj] at hyz
    exact Prod.ext hyz.1 hyz.2

theorem card_nbhd_le (Z : Finset (Site L)) (r : ℕ) : #(nbhd Z r) ≤ #Z * (2 * r + 1) ^ 2 := by
  have h : nbhd Z r = Z.biUnion fun x => nbhd {x} r := by
    ext y; simp [mem_nbhd]
  rw [h]
  exact card_biUnion_le_card_mul _ _ _ fun x _ => card_nbhd_singleton_le x r

theorem disjoint_nbhd_comm : Disjoint (nbhd Z r) Z' ↔ Disjoint Z (nbhd Z' r) := by
  simp only [Finset.disjoint_left, mem_nbhd]
  exact ⟨fun h x hx ⟨y, hy, h1⟩ => h ⟨x, hx, EvoAux.site_dist_comm x y ▸ h1⟩ hy,
    fun h y ⟨x, hx, h1⟩ hy => h hx ⟨y, hy, EvoAux.site_dist_comm x y ▸ h1⟩⟩

/-- Neighborhoods are disjoint if the two sets have a larger distance than the sum of the radii. -/
theorem disjoint_nbhd_nbhd : Disjoint (nbhd Z r) (nbhd Z' s) ↔ Disjoint Z (nbhd Z' (s + r)) := by
  rw [disjoint_nbhd_comm, nbhd_nbhd]

theorem disjoint_nbhd_iff_dist :
    Disjoint Z (nbhd Z' r) ↔ ∀ x ∈ Z, ∀ y ∈ Z', r < Site.dist y x := by
  simp only [Finset.disjoint_left, mem_nbhd, not_exists, not_and, not_le]

protected theorem DiamLE.nbhd (h : DiamLE Z d) (r : ℕ) : DiamLE (nbhd Z r) (d + 2 * r) := by
  intro x hx y hy
  obtain ⟨x', hx', h1⟩ := mem_nbhd.mp hx
  obtain ⟨y', hy', h2⟩ := mem_nbhd.mp hy
  have h3 := EvoAux.site_dist_triangle x x' y
  have h4 := EvoAux.site_dist_triangle x' y' y
  have h5 := h x' hx' y' hy'
  rw [EvoAux.site_dist_comm x x'] at h3
  omega

theorem diamLE_nbhd_singleton (x : Site L) (r : ℕ) : DiamLE (nbhd {x} r) (2 * r) := by
  simpa using (diamLE_singleton x 0).nbhd r

/-- A set of diameter `d` that meets `Z'` lies in the `d`-neighborhood of `Z'`. -/
theorem DiamLE.subset_nbhd (h : DiamLE Z d) (hZ : ¬ Disjoint Z Z') : Z ⊆ nbhd Z' d := by
  obtain ⟨x, hx, hx'⟩ := Finset.not_disjoint_iff.mp hZ
  exact fun y hy => mem_nbhd.mpr ⟨x, hx', h x hx y hy⟩

theorem DiamLE.subset_nbhd_singleton (h : DiamLE Z d) (hx : x ∈ Z) : Z ⊆ nbhd {x} d :=
  h.subset_nbhd (Finset.not_disjoint_iff.mpr ⟨x, hx, mem_singleton_self x⟩)

end Nbhd

/-! ### Cones of layered lists on the torus -/

section ConeRadius
variable {L : ℕ} {S : ι → Finset (Site L)} {l : List ι} {ls ls' : List (List ι)}
  {d k r R R' : ℕ}

/-- A layer of positions with disjoint supports of diameter at most `d`. -/
def LayerDiam (S : ι → Finset (Site L)) (l : List ι) (d : ℕ) : Prop :=
  (l.Pairwise fun i j => Disjoint (S i) (S j)) ∧ ∀ i ∈ l, DiamLE (S i) d

/-- Disjoint layers whose diameters sum to at most `R`. For lists of gates take `S = Gate.supp`. -/
def TotalDiamLE (S : ι → Finset (Site L)) (ls : List (List ι)) (R : ℕ) : Prop :=
  ∃ ds : List ℕ, List.Forall₂ (LayerDiam S) ls ds ∧ ds.sum ≤ R

theorem LayerDiam.sublist {l' : List ι} (h : LayerDiam S l d) (hs : l'.Sublist l) :
    LayerDiam S l' d := ⟨h.1.sublist hs, fun i hi => h.2 i (hs.subset hi)⟩

theorem LayerDiam.anti {S' : ι → Finset (Site L)} (h : LayerDiam S l d)
    (hS : ∀ i ∈ l, S' i ⊆ S i) : LayerDiam S' l d :=
  ⟨h.1.imp_of_mem fun hi hj h => disjoint_of_subset_left (hS _ hi)
    (disjoint_of_subset_right (hS _ hj) h), fun i hi =>
      GateCalculus.diamLE_mono (h.2 i hi) (hS i hi) le_rfl⟩

theorem LayerDiam.reverse (h : LayerDiam S l d) : LayerDiam S l.reverse d :=
  ⟨(l.reverse_perm.pairwise_iff fun h => h.symm).mpr h.1,
    fun i hi => h.2 i (List.mem_reverse.mp hi)⟩

namespace TotalDiamLE

theorem mono (h : TotalDiamLE S ls R) (hR : R ≤ R') : TotalDiamLE S ls R' := by
  obtain ⟨ds, h1, h2⟩ := h
  exact ⟨ds, h1, h2.trans hR⟩

theorem nil (S : ι → Finset (Site L)) : TotalDiamLE S [] 0 := ⟨[], .nil, le_rfl⟩

theorem cons (hl : LayerDiam S l d) (h : TotalDiamLE S ls R) : TotalDiamLE S (l :: ls) (d + R) := by
  obtain ⟨ds, h1, h2⟩ := h
  exact ⟨d :: ds, .cons hl h1, by rw [List.sum_cons]; omega⟩

theorem append (h : TotalDiamLE S ls R) (h' : TotalDiamLE S ls' R') :
    TotalDiamLE S (ls ++ ls') (R + R') := by
  obtain ⟨ds, h1, h2⟩ := h
  obtain ⟨ds', h1', h2'⟩ := h'
  exact ⟨ds ++ ds', List.rel_append h1 h1', by rw [List.sum_append]; omega⟩

/-- Layerwise sublists have no larger total diameter. -/
theorem sublist (h : TotalDiamLE S ls R) (hs : List.Forall₂ List.Sublist ls' ls) :
    TotalDiamLE S ls' R := by
  obtain ⟨ds, h1, h2⟩ := h
  refine ⟨ds, ?_, h2⟩
  clear h2
  induction hs generalizing ds with
  | nil => exact h1
  | cons hs _ ih =>
    cases h1 with
    | cons h3 h4 => exact .cons (h3.sublist hs) (ih _ h4)

theorem anti {S' : ι → Finset (Site L)} (h : TotalDiamLE S ls R)
    (hS : ∀ i ∈ ls.flatten, S' i ⊆ S i) : TotalDiamLE S' ls R := by
  obtain ⟨ds, h1, h2⟩ := h
  refine ⟨ds, ?_, h2⟩
  clear h2
  induction h1 with
  | nil => exact .nil
  | @cons l d ls ds h3 _ ih =>
    rw [List.flatten_cons] at hS
    exact .cons (h3.anti fun i hi => hS i (List.mem_append_left _ hi))
      (ih fun i hi => hS i (List.mem_append_right _ hi))

theorem filter (h : TotalDiamLE S ls R) (p : ι → Bool) :
    TotalDiamLE S (ls.map (List.filter p)) R :=
  h.sublist <| List.forall₂_map_left_iff.mpr <| List.forall₂_same.mpr fun _ _ =>
    List.filter_sublist

theorem reverse (h : TotalDiamLE S ls R) : TotalDiamLE S (ls.map List.reverse).reverse R := by
  obtain ⟨ds, h1, h2⟩ := h
  refine ⟨ds.reverse, List.rel_reverse ?_, by rwa [List.sum_reverse]⟩
  exact List.forall₂_map_left_iff.mpr (h1.imp fun _ _ h => h.reverse)

/-- The bound with the diameters given by a function of the layer. -/
theorem of_forall {d : List ι → ℕ} (h : ∀ l ∈ ls, LayerDiam S l (d l)) :
    TotalDiamLE S ls (ls.map d).sum :=
  ⟨ls.map d, List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr h), le_rfl⟩

/-- The bound with the diameters given by a function of the position of the layer. -/
theorem of_getElem {d : ℕ → ℕ} (h : ∀ k (hk : k < ls.length), LayerDiam S ls[k] (d k)) :
    TotalDiamLE S ls (∑ k ∈ range ls.length, d k) := by
  refine ⟨(List.range ls.length).map d, List.forall₂_iff_get.mpr ⟨by simp, fun k hk hk' => ?_⟩, ?_⟩
  · simpa using h k hk
  · rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

/-- `k` layers of diameter at most `r`. -/
theorem of_le (hk : ls.length ≤ k) (h : ∀ l ∈ ls, LayerDiam S l r) : TotalDiamLE S ls (k * r) := by
  refine (of_forall (d := fun _ => r) h).mono ?_
  rw [List.map_const', List.sum_replicate, smul_eq_mul]
  exact Nat.mul_le_mul_right r hk

theorem map {κ : Type*} {f : κ → ι} {ms : List (List κ)}
    (h : TotalDiamLE (fun i => S (f i)) ms R) : TotalDiamLE S (ms.map (List.map f)) R := by
  obtain ⟨ds, h1, h2⟩ := h
  refine ⟨ds, List.forall₂_map_left_iff.mpr <| h1.imp fun l d h =>
    ⟨List.pairwise_map.mpr h.1, fun i hi => ?_⟩, h2⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
  exact h.2 j hj

end TotalDiamLE

variable [NeZero L] {D : ι → Prop} [DecidablePred D] {Z W : Finset (Site L)}

/-- **The radius of a cone.** If the `k`-th layer has disjoint supports of diameter at most the
`k`-th entry of `ds` and the marked positions have supports in `W`, then everything that is
included lies within the sum of the diameters of `Z ∪ W`. -/
theorem reached_flatten_subset_nbhd {ds : List ℕ} (h : List.Forall₂ (LayerDiam S) ls ds)
    (hW : ∀ i ∈ ls.flatten, D i → S i ⊆ W) :
    Z ∪ suppUnion S (reached S D ls.flatten Z) ⊆ nbhd (Z ∪ W) ds.sum := by
  induction h generalizing Z with
  | nil => simp
  | @cons l d ls ds h1 _ ih =>
    rw [List.flatten_cons] at hW ⊢
    have ih := ih (Z := Z ∪ suppUnion S (reached S D l Z))
      fun i hi => hW i (List.mem_append_right l hi)
    rw [reached_append, suppUnion_append, ← union_assoc, List.sum_cons, ← nbhd_nbhd]
    refine ih.trans (nbhd_mono ?_ le_rfl)
    have h2 : W ⊆ nbhd (Z ∪ W) d := subset_union_right.trans (subset_nbhd _ d)
    refine union_subset (union_subset (subset_union_left.trans (subset_nbhd _ d)) ?_) h2
    rw [suppUnion_subset_iff, reached_eq_filter h1.1]
    intro i hi
    have hil := (List.mem_filter.mp hi).1
    rcases (by simpa using (List.mem_filter.mp hi).2 : D i ∨ ¬ Disjoint (S i) Z) with h3 | h3
    · exact (hW i (List.mem_append_left _ hil) h3).trans h2
    · exact (h1.2 i hil).subset_nbhd fun h4 => h3 (disjoint_of_subset_right subset_union_left h4)

namespace TotalDiamLE

theorem reached_subset (h : TotalDiamLE S ls R) (hW : ∀ i ∈ ls.flatten, D i → S i ⊆ W) :
    Z ∪ suppUnion S (reached S D ls.flatten Z) ⊆ nbhd (Z ∪ W) R := by
  obtain ⟨ds, h1, h2⟩ := h
  exact (reached_flatten_subset_nbhd h1 hW).trans (nbhd_mono Subset.rfl h2)

theorem reachedRev_subset (h : TotalDiamLE S ls R) (hW : ∀ i ∈ ls.flatten, D i → S i ⊆ W) :
    Z ∪ suppUnion S (reachedRev S D ls.flatten Z) ⊆ nbhd (Z ∪ W) R := by
  rw [reachedRev, suppUnion_reverse, List.reverse_flatten]
  refine h.reverse.reached_subset fun i hi => hW i ?_
  rw [← List.reverse_flatten] at hi
  exact List.mem_reverse.mp hi

/-- The cone of a layered list of positions, for gates inside the declared supports. -/
theorem cone_map_subset {q : ℕ} {G : ι → Gate (Site L) q} (h : TotalDiamLE S ls R)
    (hS : ∀ i ∈ ls.flatten, (G i).supp ⊆ S i) (Z : Finset (Site L)) :
    cone (ls.flatten.map G) Z ⊆ nbhd Z R := by
  have h1 := h.reached_subset (D := fun _ => False) (Z := Z) (W := ∅) fun _ _ h => h.elim
  rw [union_empty] at h1
  exact (GibbsDepth.cone_map_subset hS Z).trans h1

theorem cone_map_reverse_subset {q : ℕ} {G : ι → Gate (Site L) q} (h : TotalDiamLE S ls R)
    (hS : ∀ i ∈ ls.flatten, (G i).supp ⊆ S i) (Z : Finset (Site L)) :
    cone (ls.flatten.map G).reverse Z ⊆ nbhd Z R := by
  rw [← List.map_reverse, List.reverse_flatten]
  refine h.reverse.cone_map_subset (fun i hi => hS i ?_) Z
  rw [← List.reverse_flatten] at hi
  exact List.mem_reverse.mp hi

/-- **The cone of a layered list** stays within the sum of the layer diameters. -/
theorem cone_subset {ls : List (List (Gate (Site L) q))} (h : TotalDiamLE Gate.supp ls R)
    (Z : Finset (Site L)) : cone ls.flatten Z ⊆ nbhd Z R := by
  have h1 := h.reached_subset (D := fun _ => False) (Z := Z) (W := ∅) fun _ _ h => h.elim
  rwa [← hit_eq_reached, ← cone_eq_union, union_empty] at h1

theorem cone_reverse_subset {ls : List (List (Gate (Site L) q))} (h : TotalDiamLE Gate.supp ls R)
    (Z : Finset (Site L)) : cone ls.flatten.reverse Z ⊆ nbhd Z R := by
  rw [List.reverse_flatten]
  exact h.reverse.cone_subset Z

/-- Transported gates stay within the total diameter, also for sublists. -/
theorem cone_map_subset_of_sublist {q : ℕ} {G : ι → Gate (Site L) q} (h : TotalDiamLE S ls R)
    (hS : ∀ i ∈ ls.flatten, (G i).supp ⊆ S i) (hl : l.Sublist ls.flatten) (Z : Finset (Site L)) :
    cone (l.map G) Z ⊆ nbhd Z R :=
  (cone_sublist (hl.map G)).trans (h.cone_map_subset hS Z)

theorem cone_map_reverse_subset_of_sublist {q : ℕ} {G : ι → Gate (Site L) q}
    (h : TotalDiamLE S ls R) (hS : ∀ i ∈ ls.flatten, (G i).supp ⊆ S i)
    (hl : l.Sublist ls.flatten) (Z : Finset (Site L)) :
    cone (l.map G).reverse Z ⊆ nbhd Z R :=
  (cone_sublist (hl.map G).reverse).trans (h.cone_map_reverse_subset hS Z)

end TotalDiamLE

variable {q : ℕ} {gs : List (List (Gate (Site L) q))}

/-- If layer `k` has disjoint supports of diameter at most `d k`, cones have radius `∑ d k`. -/
theorem cone_subset_nbhd {d : ℕ → ℕ} (h : ∀ k (hk : k < gs.length),
    DisjointLayer gs[k] ∧ ∀ g ∈ gs[k], DiamLE g.supp (d k)) (Z : Finset (Site L)) :
    cone gs.flatten Z ⊆ nbhd Z (∑ k ∈ range gs.length, d k) :=
  (TotalDiamLE.of_getElem (S := Gate.supp) h).cone_subset Z

theorem cone_reverse_subset_nbhd {d : ℕ → ℕ} (h : ∀ k (hk : k < gs.length),
    DisjointLayer gs[k] ∧ ∀ g ∈ gs[k], DiamLE g.supp (d k)) (Z : Finset (Site L)) :
    cone gs.flatten.reverse Z ⊆ nbhd Z (∑ k ∈ range gs.length, d k) :=
  (TotalDiamLE.of_getElem (S := Gate.supp) h).cone_reverse_subset Z

theorem Layered.totalDiamLE (h : Layered k r gs) : TotalDiamLE Gate.supp gs (k * r) :=
  TotalDiamLE.of_le h.1 h.2

theorem Layered.cone_subset_nbhd (h : Layered k r gs) (Z : Finset (Site L)) :
    cone gs.flatten Z ⊆ nbhd Z (k * r) := h.totalDiamLE.cone_subset Z

theorem Layered.cone_reverse_subset_nbhd (h : Layered k r gs) (Z : Finset (Site L)) :
    cone gs.flatten.reverse Z ⊆ nbhd Z (k * r) := h.totalDiamLE.cone_reverse_subset Z

theorem Layered.card_cone_le (h : Layered k r gs) (Z : Finset (Site L)) :
    #(cone gs.flatten Z) ≤ #Z * (2 * (k * r) + 1) ^ 2 :=
  (card_le_card (h.cone_subset_nbhd Z)).trans (card_nbhd_le _ _)

theorem Layered.diamLE_cone (h : Layered k r gs) (hZ : DiamLE Z d) :
    DiamLE (cone gs.flatten Z) (d + 2 * (k * r)) :=
  GateCalculus.diamLE_mono (hZ.nbhd (k * r)) (h.cone_subset_nbhd Z) le_rfl

/-- The number of gates of a layered list in the cone of `Z`. -/
theorem Layered.length_hit_le (h : Layered k r gs) (Z : Finset (Site L)) :
    (hit gs.flatten Z).length ≤ k * (#Z * (2 * (k * r) + 1) ^ 2) :=
  (length_hit_flatten_le (fun l hl => (h.2 l hl).1) Z).trans <|
    Nat.mul_le_mul h.1 (h.card_cone_le Z)

end ConeRadius

/-! ### 4. Ratios of two products -/

section Ratio
variable {S : ι → Finset V} {D : ι → Prop} [DecidablePred D] {G G' : ι → Gate V q} {l : List ι}
  {p p' : ι → Bool} {Z : Finset V} {A : Op V q}

/-- The included positions and the rest, for two lists that differ at the marked positions only.
The rest is common to both lists. -/
theorem gprod_eq_inc_mul_rest (hS : ∀ i ∈ l, (G i).supp ⊆ S i) (hS' : ∀ i ∈ l, (G' i).supp ⊆ S i)
    (h : ∀ i ∈ l, ¬ D i → (G i).op = (G' i).op) :
    gprod (l.map G) =
        gprod ((reachedRev S D l ∅).map G) * gprod ((unreachedRev S D l ∅).map G) ∧
      gprod (l.map G') =
        gprod ((reachedRev S D l ∅).map G') * gprod ((unreachedRev S D l ∅).map G) := by
  refine ⟨gprod_eq_reachedRev_mul_unreachedRev D hS ∅, ?_⟩
  rw [gprod_eq_reachedRev_mul_unreachedRev D hS' ∅, gprod_map_congr fun i hi =>
    (h i ((unreachedRev_sublist S D l ∅).subset hi) (of_mem_unreachedRev hi).1).symm]

/-- The mirror image: the rest is on the left. -/
theorem gprod_eq_rest_mul_inc (hS : ∀ i ∈ l, (G i).supp ⊆ S i) (hS' : ∀ i ∈ l, (G' i).supp ⊆ S i)
    (h : ∀ i ∈ l, ¬ D i → (G i).op = (G' i).op) :
    gprod (l.map G) = gprod ((unreached S D l ∅).map G) * gprod ((reached S D l ∅).map G) ∧
      gprod (l.map G') = gprod ((unreached S D l ∅).map G) * gprod ((reached S D l ∅).map G') := by
  refine ⟨gprod_eq_unreached_mul_reached D hS ∅, ?_⟩
  rw [gprod_eq_unreached_mul_reached D hS' ∅, gprod_map_congr fun i hi =>
    (h i ((unreached_sublist S D l ∅).subset hi) (of_mem_unreached hi).1).symm]

/-- **Cancellation in a ratio.** If two lists differ at the marked positions only, the ratio on
the left sees just the marked positions and the positions that they reach, reading from the last
position to the first. -/
theorem ratio_eq_left (hS : ∀ i ∈ l, (G i).supp ⊆ S i) (hS' : ∀ i ∈ l, (G' i).supp ⊆ S i)
    (h : ∀ i ∈ l, ¬ D i → (G i).op = (G' i).op) :
    gprod (l.map G') * ginv (l.map G) =
      gprod ((reachedRev S D l ∅).map G') * ginv ((reachedRev S D l ∅).map G) := by
  simpa only [mul_one] using conj_eq_reachedRev (SupportedOn.one ∅) hS hS' h

theorem supportedOn_ratio_left (hS : ∀ i ∈ l, (G i).supp ⊆ S i)
    (hS' : ∀ i ∈ l, (G' i).supp ⊆ S i) (h : ∀ i ∈ l, ¬ D i → (G i).op = (G' i).op) :
    SupportedOn (suppUnion S (reachedRev S D l ∅)) (gprod (l.map G') * ginv (l.map G)) := by
  simpa only [mul_one, empty_union] using supportedOn_conj_reachedRev (SupportedOn.one ∅) hS hS' h

/-- The mirror image of `ratio_eq_left`, reading from the first position. -/
theorem ratio_eq_right (hS : ∀ i ∈ l, (G i).supp ⊆ S i) (hS' : ∀ i ∈ l, (G' i).supp ⊆ S i)
    (h : ∀ i ∈ l, ¬ D i → (G i).op = (G' i).op) :
    ginv (l.map G) * gprod (l.map G') =
      ginv ((reached S D l ∅).map G) * gprod ((reached S D l ∅).map G') := by
  simpa only [mul_one] using conj_eq_reached (SupportedOn.one ∅) hS hS' h

theorem supportedOn_ratio_right (hS : ∀ i ∈ l, (G i).supp ⊆ S i)
    (hS' : ∀ i ∈ l, (G' i).supp ⊆ S i) (h : ∀ i ∈ l, ¬ D i → (G i).op = (G' i).op) :
    SupportedOn (suppUnion S (reached S D l ∅)) (ginv (l.map G) * gprod (l.map G')) := by
  simpa only [mul_one, empty_union] using supportedOn_conj_reached (SupportedOn.one ∅) hS hS' h

/-- `(gprod l') (gprod l)⁻¹` as a gate, for two lists that differ at the marked positions. -/
@[simps] def Gate.ratioLeft (S : ι → Finset V) (D : ι → Prop) [DecidablePred D] (l : List ι)
    (G G' : ι → Gate V q) (hS : ∀ i ∈ l, (G i).supp ⊆ S i) (hS' : ∀ i ∈ l, (G' i).supp ⊆ S i)
    (h : ∀ i ∈ l, ¬ D i → (G i).op = (G' i).op) : Gate V q where
  supp := suppUnion S (reachedRev S D l ∅)
  op := gprod (l.map G') * ginv (l.map G)
  inv := gprod (l.map G) * ginv (l.map G')
  supp_op := supportedOn_ratio_left hS hS' h
  supp_inv := supportedOn_ratio_left hS' hS fun i hi hD => (h i hi hD).symm
  op_inv := by rw [← mul_assoc, mul_ginv_mul_gprod, gprod_mul_ginv]
  inv_op := by rw [← mul_assoc, mul_ginv_mul_gprod, gprod_mul_ginv]

/-- `(gprod l)⁻¹ (gprod l')` as a gate, for two lists that differ at the marked positions. -/
@[simps] def Gate.ratioRight (S : ι → Finset V) (D : ι → Prop) [DecidablePred D] (l : List ι)
    (G G' : ι → Gate V q) (hS : ∀ i ∈ l, (G i).supp ⊆ S i) (hS' : ∀ i ∈ l, (G' i).supp ⊆ S i)
    (h : ∀ i ∈ l, ¬ D i → (G i).op = (G' i).op) : Gate V q where
  supp := suppUnion S (reached S D l ∅)
  op := ginv (l.map G) * gprod (l.map G')
  inv := ginv (l.map G') * gprod (l.map G)
  supp_op := supportedOn_ratio_right hS hS' h
  supp_inv := supportedOn_ratio_right hS' hS fun i hi hD => (h i hi hD).symm
  op_inv := by rw [← mul_assoc, mul_gprod_mul_ginv, ginv_mul_gprod]
  inv_op := by rw [← mul_assoc, mul_gprod_mul_ginv, ginv_mul_gprod]

/-! #### Lists obtained by deleting gates

Both lists are sublists of a common list, described by the predicates `p` and `p'`. A deleted gate
is a placeholder with the identity matrix. -/

/-- Cancellation outside a cone for two sublists of a common list. A position has to be marked if
it is deleted from one list only, or if the two gates there are different. -/
theorem conj_filter_eq_reached (hA : SupportedOn Z A) (hS : ∀ i ∈ l, p i → (G i).supp ⊆ S i)
    (hS' : ∀ i ∈ l, p' i → (G' i).supp ⊆ S i)
    (h : ∀ i ∈ l, ¬ D i → p i = p' i ∧ (p i → (G i).op = (G' i).op)) :
    ginv ((l.filter p).map G) * A * gprod ((l.filter p').map G') =
        ginv (((reached S D l Z).filter p).map G) * A *
          gprod (((reached S D l Z).filter p').map G') ∧
      SupportedOn (Z ∪ suppUnion S (reached S D l Z))
        (ginv ((l.filter p).map G) * A * gprod ((l.filter p').map G')) := by
  have h1 : ∀ i ∈ l, (if p i then G i else Gate.idle (S i)).supp ⊆ S i := fun i hi => by
    split_ifs with hp
    exacts [hS i hi hp, Subset.rfl]
  have h2 : ∀ i ∈ l, (if p' i then G' i else Gate.idle (S i)).supp ⊆ S i := fun i hi => by
    split_ifs with hp
    exacts [hS' i hi hp, Subset.rfl]
  have h3 : ∀ i ∈ l, ¬ D i → (if p i then G i else Gate.idle (S i)).op =
      (if p' i then G' i else Gate.idle (S i)).op := fun i hi hD => by
    obtain ⟨h4, h5⟩ := h i hi hD
    rw [← h4]
    split_ifs with hp
    exacts [h5 hp, rfl]
  have h4 := conj_eq_reached hA h1 h2 h3
  have h5 := supportedOn_conj_reached hA h1 h2 h3
  simp only [ginv_map_idle, gprod_map_idle] at h4 h5
  exact ⟨h4, h5⟩

theorem conj_filter_eq_reachedRev (hA : SupportedOn Z A) (hS : ∀ i ∈ l, p i → (G i).supp ⊆ S i)
    (hS' : ∀ i ∈ l, p' i → (G' i).supp ⊆ S i)
    (h : ∀ i ∈ l, ¬ D i → p i = p' i ∧ (p i → (G i).op = (G' i).op)) :
    gprod ((l.filter p').map G') * A * ginv ((l.filter p).map G) =
        gprod (((reachedRev S D l Z).filter p').map G') * A *
          ginv (((reachedRev S D l Z).filter p).map G) ∧
      SupportedOn (Z ∪ suppUnion S (reachedRev S D l Z))
        (gprod ((l.filter p').map G') * A * ginv ((l.filter p).map G)) := by
  have h1 : ∀ i ∈ l, (if p i then G i else Gate.idle (S i)).supp ⊆ S i := fun i hi => by
    split_ifs with hp
    exacts [hS i hi hp, Subset.rfl]
  have h2 : ∀ i ∈ l, (if p' i then G' i else Gate.idle (S i)).supp ⊆ S i := fun i hi => by
    split_ifs with hp
    exacts [hS' i hi hp, Subset.rfl]
  have h3 : ∀ i ∈ l, ¬ D i → (if p i then G i else Gate.idle (S i)).op =
      (if p' i then G' i else Gate.idle (S i)).op := fun i hi hD => by
    obtain ⟨h4, h5⟩ := h i hi hD
    rw [← h4]
    split_ifs with hp
    exacts [h5 hp, rfl]
  have h4 := conj_eq_reachedRev hA h1 h2 h3
  have h5 := supportedOn_conj_reachedRev hA h1 h2 h3
  simp only [ginv_map_idle, gprod_map_idle] at h4 h5
  exact ⟨h4, h5⟩

/-- The ratio on the left of two sublists of a common list. -/
theorem ratio_filter_eq_left (hS : ∀ i ∈ l, p i → (G i).supp ⊆ S i)
    (hS' : ∀ i ∈ l, p' i → (G' i).supp ⊆ S i)
    (h : ∀ i ∈ l, ¬ D i → p i = p' i ∧ (p i → (G i).op = (G' i).op)) :
    gprod ((l.filter p').map G') * ginv ((l.filter p).map G) =
        gprod (((reachedRev S D l ∅).filter p').map G') *
          ginv (((reachedRev S D l ∅).filter p).map G) ∧
      SupportedOn (suppUnion S (reachedRev S D l ∅))
        (gprod ((l.filter p').map G') * ginv ((l.filter p).map G)) := by
  simpa only [mul_one, empty_union] using conj_filter_eq_reachedRev (SupportedOn.one ∅) hS hS' h

/-- The ratio on the right of two sublists of a common list. -/
theorem ratio_filter_eq_right (hS : ∀ i ∈ l, p i → (G i).supp ⊆ S i)
    (hS' : ∀ i ∈ l, p' i → (G' i).supp ⊆ S i)
    (h : ∀ i ∈ l, ¬ D i → p i = p' i ∧ (p i → (G i).op = (G' i).op)) :
    ginv ((l.filter p).map G) * gprod ((l.filter p').map G') =
        ginv (((reached S D l ∅).filter p).map G) *
          gprod (((reached S D l ∅).filter p').map G') ∧
      SupportedOn (suppUnion S (reached S D l ∅))
        (ginv ((l.filter p).map G) * gprod ((l.filter p').map G')) := by
  simpa only [mul_one, empty_union] using conj_filter_eq_reached (SupportedOn.one ∅) hS hS' h

/-- Deleting the gates with `p i = false` from a list, with the ratio on the left. -/
theorem ratio_delete_eq_left (hS : ∀ i ∈ l, (G i).supp ⊆ S i) (p : ι → Bool) :
    gprod ((l.filter p).map G) * ginv (l.map G) =
        gprod (((reachedRev S (fun i => p i = false) l ∅).filter p).map G) *
          ginv ((reachedRev S (fun i => p i = false) l ∅).map G) ∧
      SupportedOn (suppUnion S (reachedRev S (fun i => p i = false) l ∅))
        (gprod ((l.filter p).map G) * ginv (l.map G)) := by
  have h := ratio_filter_eq_left (S := S) (D := fun i => p i = false) (p := fun _ => true)
    (p' := p) (G := G) (G' := G) (l := l) (fun i hi _ => hS i hi) (fun i hi _ => hS i hi)
    fun i _ hD => ⟨by simpa using hD, fun _ => rfl⟩
  simpa only [List.filter_true] using h

/-- Deleting the gates with `p i = false` from a list, with the ratio on the right. -/
theorem ratio_delete_eq_right (hS : ∀ i ∈ l, (G i).supp ⊆ S i) (p : ι → Bool) :
    ginv (l.map G) * gprod ((l.filter p).map G) =
        ginv ((reached S (fun i => p i = false) l ∅).map G) *
          gprod (((reached S (fun i => p i = false) l ∅).filter p).map G) ∧
      SupportedOn (suppUnion S (reached S (fun i => p i = false) l ∅))
        (ginv (l.map G) * gprod ((l.filter p).map G)) := by
  have h := ratio_filter_eq_right (S := S) (D := fun i => p i = false) (p := fun _ => true)
    (p' := p) (G := G) (G' := G) (l := l) (fun i hi _ => hS i hi) (fun i hi _ => hS i hi)
    fun i _ hD => ⟨by simpa using hD, fun _ => rfl⟩
  simpa only [List.filter_true] using h

end Ratio

section RatioRadius
variable {L : ℕ} [NeZero L] {S : ι → Finset (Site L)} {D : ι → Prop} [DecidablePred D]
  {ls : List (List ι)} {R : ℕ}

/-- **The support of a ratio.** For layered positions it lies within the sum of the layer diameters
of the supports of the marked positions. -/
theorem TotalDiamLE.suppUnion_reachedRev_subset (h : TotalDiamLE S ls R) :
    suppUnion S (reachedRev S D ls.flatten ∅) ⊆
      nbhd (suppUnion S (ls.flatten.filter fun i => D i)) R := by
  have h1 := h.reachedRev_subset (D := D) (Z := ∅)
    (W := suppUnion S (ls.flatten.filter fun i => D i)) fun i hi hD =>
      subset_suppUnion (List.mem_filter.mpr ⟨hi, by simpa using hD⟩)
  rwa [empty_union, empty_union] at h1

theorem TotalDiamLE.suppUnion_reached_subset (h : TotalDiamLE S ls R) :
    suppUnion S (reached S D ls.flatten ∅) ⊆
      nbhd (suppUnion S (ls.flatten.filter fun i => D i)) R := by
  have h1 := h.reached_subset (D := D) (Z := ∅)
    (W := suppUnion S (ls.flatten.filter fun i => D i)) fun i hi hD =>
      subset_suppUnion (List.mem_filter.mpr ⟨hi, by simpa using hD⟩)
  rwa [empty_union, empty_union] at h1

/-- **Ratios of layered lists are local.** The ratio on the left of two layered lists that differ
at the marked positions lies within the total diameter of the marked supports. -/
theorem TotalDiamLE.supportedOn_ratio_left {q : ℕ} {G G' : ι → Gate (Site L) q}
    (h : TotalDiamLE S ls R) (hS : ∀ i ∈ ls.flatten, (G i).supp ⊆ S i)
    (hS' : ∀ i ∈ ls.flatten, (G' i).supp ⊆ S i)
    (hD : ∀ i ∈ ls.flatten, ¬ D i → (G i).op = (G' i).op) :
    SupportedOn (nbhd (suppUnion S (ls.flatten.filter fun i => D i)) R)
      (gprod (ls.flatten.map G') * ginv (ls.flatten.map G)) :=
  (GibbsDepth.supportedOn_ratio_left hS hS' hD).mono h.suppUnion_reachedRev_subset

theorem TotalDiamLE.supportedOn_ratio_right {q : ℕ} {G G' : ι → Gate (Site L) q}
    (h : TotalDiamLE S ls R) (hS : ∀ i ∈ ls.flatten, (G i).supp ⊆ S i)
    (hS' : ∀ i ∈ ls.flatten, (G' i).supp ⊆ S i)
    (hD : ∀ i ∈ ls.flatten, ¬ D i → (G i).op = (G' i).op) :
    SupportedOn (nbhd (suppUnion S (ls.flatten.filter fun i => D i)) R)
      (ginv (ls.flatten.map G) * gprod (ls.flatten.map G')) :=
  (GibbsDepth.supportedOn_ratio_right hS hS' hD).mono h.suppUnion_reached_subset

end RatioRadius

/-! ### 5. Norms -/

namespace GateCalculus

theorem norm_one_le : ‖(1 : Op V q)‖ ≤ 1 := by
  have h := norm_one_submatrix_le (m := Word V q) Function.injective_id
  rwa [submatrix_id_id] at h

theorem norm_le_norm_sub_one_add (A : Op V q) : ‖A‖ ≤ ‖A - 1‖ + 1 := by
  have h := norm_add_le (A - 1) 1
  rw [sub_add_cancel] at h
  exact h.trans (add_le_add_right norm_one_le _)

/-- In exponential form, `(1 + a) e^s ≤ e^(a + s)`. -/
theorem add_exp_le (a s : ℝ) : (1 + a) * Real.exp s ≤ Real.exp (a + s) := by
  rw [Real.exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp a]) (Real.exp_pos s).le

theorem exp_sub_one_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.exp a - 1) + (Real.exp b - 1) ≤ Real.exp (a + b) - 1 := by
  rw [Real.exp_add]
  nlinarith [Real.one_le_exp ha, Real.one_le_exp hb]

theorem exp_sub_one_le_two_mul {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.exp x - 1 ≤ 2 * x := by
  have h := Real.abs_exp_sub_one_sub_id_le (x := x) (by rwa [abs_of_nonneg h0])
  nlinarith [abs_le.mp h]

end GateCalculus

open GateCalculus

section GateNorms
variable {g h : Gate V q} {c c' η : ℝ}

theorem Gate.size_nonneg (g : Gate V q) : 0 ≤ g.size := by unfold Gate.size; positivity

@[simp] theorem Gate.size_symm (g : Gate V q) : g.symm.size = g.size := add_comm _ _

@[simp] theorem Gate.size_adj (g : Gate V q) : g.adj.size = g.size := by
  have h : ∀ A : Op V q, ‖Aᴴ - 1‖ = ‖A - 1‖ := fun A => by
    rw [← l2_opNorm_conjTranspose (A - 1), conjTranspose_sub, conjTranspose_one]
  exact congrArg₂ (· + ·) (h _) (h _)

@[simp] theorem Gate.size_idle (Z : Finset V) : (Gate.idle Z : Gate V q).size = 0 := by
  change ‖(1 : Op V q) - 1‖ + ‖(1 : Op V q) - 1‖ = 0
  rw [sub_self, norm_zero, add_zero]

@[simp] theorem Gate.size_widen (g : Gate V q) (Z : Finset V) (h : g.supp ⊆ Z) :
    (g.widen Z h).size = g.size := rfl

theorem Gate.norm_op_sub_one_le (g : Gate V q) : ‖g.op - 1‖ ≤ g.size :=
  le_add_of_nonneg_right (norm_nonneg _)

theorem Gate.norm_inv_sub_one_le (g : Gate V q) : ‖g.inv - 1‖ ≤ g.size :=
  le_add_of_nonneg_left (norm_nonneg _)

theorem Gate.CostLE.mono (h : g.CostLE c) (hc : c ≤ c') : g.CostLE c' :=
  ⟨h.1.trans (Real.exp_le_exp.mpr hc), h.2.trans (Real.exp_le_exp.mpr hc)⟩

theorem Gate.CostLE.symm (h : g.CostLE c) : g.symm.CostLE c := ⟨h.2, h.1⟩

theorem Gate.CostLE.adj (h : g.CostLE c) : g.adj.CostLE c :=
  ⟨(l2_opNorm_conjTranspose _).trans_le h.1, (l2_opNorm_conjTranspose _).trans_le h.2⟩

theorem Gate.CostLE.mul (hg : g.CostLE c) (hh : h.CostLE c') : (g.mul h).CostLE (c + c') := by
  constructor
  · rw [Real.exp_add]
    exact (norm_mul_le _ _).trans (mul_le_mul hg.1 hh.1 (norm_nonneg _) (Real.exp_pos _).le)
  · rw [add_comm, Real.exp_add]
    exact (norm_mul_le _ _).trans (mul_le_mul hh.2 hg.2 (norm_nonneg _) (Real.exp_pos _).le)

/-- Logarithmic costs are nonnegative, unless there are no words. -/
theorem Gate.CostLE.nonneg [Nonempty (Word V q)] (h : g.CostLE c) : 0 ≤ c := by
  have h1 : (1 : ℝ) ≤ Real.exp c * Real.exp c := by
    calc (1 : ℝ) = ‖g.op * g.inv‖ := by rw [g.op_inv, CStarRing.norm_one]
      _ ≤ ‖g.op‖ * ‖g.inv‖ := norm_mul_le _ _
      _ ≤ _ := mul_le_mul h.1 h.2 (norm_nonneg _) (Real.exp_pos _).le
  rw [← Real.exp_add, Real.one_le_exp_iff] at h1
  linarith

/-- The cost of a weak change is at most its size. -/
theorem Gate.costLE_size (g : Gate V q) : g.CostLE g.size := by
  have h : ∀ A : Op V q, ‖A - 1‖ ≤ g.size → ‖A‖ ≤ Real.exp g.size := fun A hA =>
    ((norm_le_norm_sub_one_add A).trans (add_le_add_left hA 1)).trans
      (Real.add_one_le_exp g.size)
  exact ⟨h _ g.norm_op_sub_one_le, h _ g.norm_inv_sub_one_le⟩

theorem Gate.IsUnitary.norm_op_le (hg : g.IsUnitary) : ‖g.op‖ ≤ 1 := by
  rw [← mul_one g.op, CStarRing.norm_mem_unitary_mul (1 : Op V q) hg]
  exact norm_one_le

theorem Gate.IsUnitary.norm_inv_le (hg : g.IsUnitary) : ‖g.inv‖ ≤ 1 := hg.symm.norm_op_le

/-- Unitary gates have no cost. -/
theorem Gate.IsUnitary.costLE (hg : g.IsUnitary) (hc : 0 ≤ c) : g.CostLE c :=
  ⟨hg.norm_op_le.trans (Real.one_le_exp hc), hg.norm_inv_le.trans (Real.one_le_exp hc)⟩

open Classical in
/-- The default cost of a gate in a product of unitaries and weak changes. Unitary gates are
free. -/
def Gate.cost (g : Gate V q) : ℝ := if g.IsUnitary then 0 else g.size

theorem Gate.costLE_cost (g : Gate V q) : g.CostLE g.cost := by
  unfold Gate.cost
  split_ifs with h
  exacts [h.costLE le_rfl, g.costLE_size]

theorem Gate.cost_nonneg (g : Gate V q) : 0 ≤ g.cost := by
  unfold Gate.cost
  split_ifs
  exacts [le_rfl, g.size_nonneg]

theorem Gate.IsUnitary.cost_eq (hg : g.IsUnitary) : g.cost = 0 := if_pos hg

theorem Gate.cost_le_size (g : Gate V q) : g.cost ≤ g.size := by
  unfold Gate.cost
  split_ifs
  exacts [g.size_nonneg, le_rfl]

/-- Each gate of a branch product costs at most `η`. -/
theorem Gate.costLE_of_isUnitary_or_size_le (h : g.IsUnitary ∨ g.size ≤ η) (hη : 0 ≤ η) :
    g.CostLE η := h.elim (fun h => h.costLE hη) fun h => g.costLE_size.mono h

end GateNorms

section ListNorms
variable {l l₁ l₂ : List (Gate V q)} {Z : Finset V} {m : List ι} {G G' : ι → Gate V q}

theorem norm_gprod_le (l : List (Gate V q)) : ‖gprod l‖ ≤ (l.map fun g => ‖g.op‖).prod := by
  induction l with
  | nil => exact norm_one_le
  | cons g l ih =>
    rw [gprod_cons, List.map_cons, List.prod_cons]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

theorem norm_ginv_le (l : List (Gate V q)) : ‖ginv l‖ ≤ (l.map fun g => ‖g.inv‖).prod := by
  induction l with
  | nil => exact norm_one_le
  | cons g l ih =>
    rw [ginv_cons, List.map_cons, List.prod_cons, mul_comm ‖g.inv‖]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))

/-- Logarithmic costs add. The costs may depend on the position. -/
theorem norm_gprod_map_le_exp {c : ι → ℝ} (h : ∀ i ∈ m, (G i).CostLE (c i)) :
    ‖gprod (m.map G)‖ ≤ Real.exp (m.map c).sum := by
  induction m with
  | nil => exact norm_one_le.trans_eq Real.exp_zero.symm
  | cons i m ih =>
    have ih := ih fun j hj => h j (List.mem_cons_of_mem i hj)
    rw [List.map_cons, gprod_cons, List.map_cons, List.sum_cons, Real.exp_add]
    exact (norm_mul_le _ _).trans
      (mul_le_mul (h i List.mem_cons_self).1 ih (norm_nonneg _) (Real.exp_pos _).le)

theorem norm_ginv_map_le_exp {c : ι → ℝ} (h : ∀ i ∈ m, (G i).CostLE (c i)) :
    ‖ginv (m.map G)‖ ≤ Real.exp (m.map c).sum := by
  have h1 := norm_gprod_map_le_exp (G := fun i => (G i).symm) (m := m.reverse) (c := c)
    fun i hi => (h i (List.mem_reverse.mp hi)).symm
  rwa [gprod_map_symm, List.reverse_reverse, List.map_reverse, List.sum_reverse] at h1

theorem norm_gprod_le_exp {c : Gate V q → ℝ} (h : ∀ g ∈ l, g.CostLE (c g)) :
    ‖gprod l‖ ≤ Real.exp (l.map c).sum := by
  have h1 := norm_gprod_map_le_exp (G := id) (m := l) h
  rwa [List.map_id] at h1

theorem norm_ginv_le_exp {c : Gate V q → ℝ} (h : ∀ g ∈ l, g.CostLE (c g)) :
    ‖ginv l‖ ≤ Real.exp (l.map c).sum := by
  have h1 := norm_ginv_map_le_exp (G := id) (m := l) h
  rwa [List.map_id] at h1

/-- The same with a uniform cost. -/
theorem norm_gprod_le_exp_length {c : ℝ} (h : ∀ g ∈ l, g.CostLE c) :
    ‖gprod l‖ ≤ Real.exp (l.length * c) := by
  have h1 := norm_gprod_le_exp (c := fun _ => c) h
  rwa [List.map_const', List.sum_replicate, nsmul_eq_mul] at h1

theorem norm_ginv_le_exp_length {c : ℝ} (h : ∀ g ∈ l, g.CostLE c) :
    ‖ginv l‖ ≤ Real.exp (l.length * c) := by
  have h1 := norm_ginv_le_exp (c := fun _ => c) h
  rwa [List.map_const', List.sum_replicate, nsmul_eq_mul] at h1

/-- The cost of a group is at most the sum of the costs. -/
theorem Gate.costLE_group {c : Gate V q → ℝ} (h : ∀ g ∈ l, g.supp ⊆ Z)
    (hc : ∀ g ∈ l, g.CostLE (c g)) : (Gate.group Z l h).CostLE (l.map c).sum :=
  ⟨norm_gprod_le_exp hc, norm_ginv_le_exp hc⟩

theorem Gate.costLE_ofList {c : Gate V q → ℝ} (hc : ∀ g ∈ l, g.CostLE (c g)) :
    (Gate.ofList l).CostLE (l.map c).sum := Gate.costLE_group _ hc

/-- A product of matrices close to the identity. -/
theorem norm_gprod_sub_one_le_exp (l : List (Gate V q)) :
    ‖gprod l - 1‖ ≤ Real.exp (l.map fun g => ‖g.op - 1‖).sum - 1 := by
  induction l with
  | nil =>
    change ‖(1 : Op V q) - 1‖ ≤ Real.exp 0 - 1
    rw [sub_self, norm_zero, Real.exp_zero, sub_self]
  | cons g l ih =>
    have e : gprod (g :: l) - 1 = (g.op - 1) * gprod l + (gprod l - 1) := by
      rw [gprod_cons, sub_mul, one_mul]; abel
    have h1 : ‖gprod l‖ ≤ Real.exp (l.map fun g => ‖g.op - 1‖).sum := by
      linarith [norm_le_norm_sub_one_add (gprod l)]
    have h3 := add_exp_le ‖g.op - 1‖ (l.map fun g => ‖g.op - 1‖).sum
    have h4 := mul_le_mul_of_nonneg_left h1 (norm_nonneg (g.op - 1))
    rw [e, List.map_cons, List.sum_cons]
    linarith [norm_add_le ((g.op - 1) * gprod l) (gprod l - 1), norm_mul_le (g.op - 1) (gprod l)]

theorem norm_ginv_sub_one_le_exp (l : List (Gate V q)) :
    ‖ginv l - 1‖ ≤ Real.exp (l.map fun g => ‖g.inv - 1‖).sum - 1 := by
  have h := norm_gprod_sub_one_le_exp (l.reverse.map Gate.symm)
  rw [← ginv_eq_gprod, List.map_map, List.map_reverse, List.sum_reverse] at h
  exact h

/-- **A product of weak changes is close to the identity.** -/
theorem norm_gprod_sub_one_le (l : List (Gate V q)) :
    ‖gprod l - 1‖ ≤ Real.exp (l.map Gate.size).sum - 1 :=
  (norm_gprod_sub_one_le_exp l).trans <| sub_le_sub_right (Real.exp_le_exp.mpr <|
    List.sum_le_sum fun g _ => g.norm_op_sub_one_le) 1

theorem norm_ginv_sub_one_le (l : List (Gate V q)) :
    ‖ginv l - 1‖ ≤ Real.exp (l.map Gate.size).sum - 1 :=
  (norm_ginv_sub_one_le_exp l).trans <| sub_le_sub_right (Real.exp_le_exp.mpr <|
    List.sum_le_sum fun g _ => g.norm_inv_sub_one_le) 1

/-- **A group of weak changes is a weak change.** -/
theorem Gate.size_group_le (h : ∀ g ∈ l, g.supp ⊆ Z) :
    (Gate.group Z l h).size ≤ Real.exp (l.map Gate.size).sum - 1 := by
  have h0 : ∀ f : Gate V q → ℝ, (∀ g, 0 ≤ f g) → 0 ≤ (l.map f).sum := fun f hf =>
    List.sum_nonneg fun x hx => by
      obtain ⟨g, _, rfl⟩ := List.mem_map.mp hx
      exact hf g
  have h1 := exp_sub_one_add_le (h0 (fun g => ‖g.op - 1‖) fun _ => norm_nonneg _)
    (h0 (fun g => ‖g.inv - 1‖) fun _ => norm_nonneg _)
  rw [← List.sum_map_add] at h1
  exact (add_le_add (norm_gprod_sub_one_le_exp l) (norm_ginv_sub_one_le_exp l)).trans h1

theorem Gate.size_ofList_le (l : List (Gate V q)) :
    (Gate.ofList l).size ≤ Real.exp (l.map Gate.size).sum - 1 := Gate.size_group_le _

theorem Gate.size_mul_le (g h : Gate V q) :
    (g.mul h).size ≤ Real.exp (g.size + h.size) - 1 := by
  have h1 := Gate.size_ofList_le [g, h]
  rw [List.map_cons, List.map_singleton, List.sum_cons, List.sum_singleton] at h1
  have e : (Gate.ofList [g, h]).op = (g.mul h).op := by
    rw [Gate.ofList_op, gprod_cons, gprod_singleton]; rfl
  rwa [Gate.size, e, Gate.inv_eq_of_op_eq e] at h1

theorem Gate.size_group_le_two_mul (h : ∀ g ∈ l, g.supp ⊆ Z) (hs : (l.map Gate.size).sum ≤ 1) :
    (Gate.group Z l h).size ≤ 2 * (l.map Gate.size).sum :=
  (Gate.size_group_le h).trans <| exp_sub_one_le_two_mul (List.sum_nonneg fun x hx => by
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hx
    exact g.size_nonneg) hs

/-- Multiplying `B` by matrices close to the identity on both sides changes it little. -/
theorem norm_mul_mul_sub_le {P Q : Op V q} {a b : ℝ} (hP : ‖P - 1‖ ≤ Real.exp a - 1)
    (hQ : ‖Q - 1‖ ≤ Real.exp b - 1) (B : Op V q) :
    ‖P * B * Q - B‖ ≤ ‖B‖ * (Real.exp (a + b) - 1) := by
  have e : P * B * Q - B = (P - 1) * B * Q + B * (Q - 1) := by
    rw [sub_mul, sub_mul, one_mul, mul_sub, mul_one]; abel
  have h3 : ‖Q‖ ≤ Real.exp b := by linarith [norm_le_norm_sub_one_add Q]
  have h6 : ‖(P - 1) * B * Q‖ ≤ (Real.exp a - 1) * ‖B‖ * Real.exp b :=
    (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right hP (norm_nonneg B))) h3 (norm_nonneg _)
      (mul_nonneg ((norm_nonneg _).trans hP) (norm_nonneg B)))
  have h7 := (norm_mul_le B (Q - 1)).trans (mul_le_mul_of_nonneg_left hQ (norm_nonneg B))
  rw [e, Real.exp_add]
  refine (norm_add_le _ _).trans ((add_le_add h6 h7).trans_eq ?_)
  ring

/-- Conjugation by a product of weak changes is close to the identity. -/
theorem norm_conj_reverse_sub_le (l : List (Gate V q)) (B : Op V q) :
    ‖gprod l * B * ginv l - B‖ ≤ ‖B‖ * (Real.exp (l.map Gate.size).sum - 1) := by
  have h : (l.map Gate.size).sum =
      (l.map fun g => ‖g.op - 1‖).sum + (l.map fun g => ‖g.inv - 1‖).sum := List.sum_map_add
  rw [h]
  exact norm_mul_mul_sub_le (norm_gprod_sub_one_le_exp l) (norm_ginv_sub_one_le_exp l) B

theorem norm_conj_sub_le (l : List (Gate V q)) (B : Op V q) :
    ‖ginv l * B * gprod l - B‖ ≤ ‖B‖ * (Real.exp (l.map Gate.size).sum - 1) := by
  have h : (l.map Gate.size).sum =
      (l.map fun g => ‖g.op - 1‖).sum + (l.map fun g => ‖g.inv - 1‖).sum := List.sum_map_add
  rw [h, add_comm]
  exact norm_mul_mul_sub_le (norm_ginv_sub_one_le_exp l) (norm_gprod_sub_one_le_exp l) B

theorem Gate.isUnitary_group (h : ∀ g ∈ l, g.supp ⊆ Z) (hu : ∀ g ∈ l, g.IsUnitary) :
    (Gate.group Z l h).IsUnitary := gprod_mem_unitary hu

theorem Gate.isUnitary_ofList (hu : ∀ g ∈ l, g.IsUnitary) : (Gate.ofList l).IsUnitary :=
  gprod_mem_unitary hu

end ListNorms

/-! #### Norms of conjugations and ratios -/

section ConjNorms
variable {l : List (Gate V q)} {Z : Finset V} {A : Op V q} {S : ι → Finset V} {D : ι → Prop}
  [DecidablePred D] {G G' : ι → Gate V q} {m : List ι}

/-- **The cost of a conjugation** is the cost of the gates in the cone. -/
theorem norm_conj_le {c : Gate V q → ℝ} (hA : SupportedOn Z A)
    (h : ∀ g ∈ hit l Z, g.CostLE (c g)) :
    ‖ginv l * A * gprod l‖ ≤ ‖A‖ * Real.exp (2 * ((hit l Z).map c).sum) := by
  rw [conj_eq_hit l hA, two_mul, Real.exp_add, ← mul_assoc, mul_comm ‖A‖]
  exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (norm_ginv_le_exp h) (norm_nonneg _))) (norm_gprod_le_exp h)
    (norm_nonneg _) (by positivity))

theorem norm_conj_reverse_le {c : Gate V q → ℝ} (hA : SupportedOn Z A)
    (h : ∀ g ∈ hit l.reverse Z, g.CostLE (c g)) :
    ‖gprod l * A * ginv l‖ ≤ ‖A‖ * Real.exp (2 * ((hit l.reverse Z).map c).sum) := by
  have h' : ∀ g ∈ (hit l.reverse Z).reverse, g.CostLE (c g) := fun g hg =>
    h g (List.mem_reverse.mp hg)
  have h1 := norm_gprod_le_exp h'
  have h2 := norm_ginv_le_exp h'
  rw [List.map_reverse, List.sum_reverse] at h1 h2
  rw [conj_eq_hit_reverse l hA, two_mul, Real.exp_add, ← mul_assoc, mul_comm ‖A‖]
  exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))) h2 (norm_nonneg _) (by positivity))

/-- A list of unitary gates preserves the norm. -/
theorem norm_conj_of_isUnitary (h : ∀ g ∈ l, g.IsUnitary) (A : Op V q) :
    ‖ginv l * A * gprod l‖ = ‖A‖ := by
  rw [CStarRing.norm_mul_mem_unitary (ginv l * A) (gprod_mem_unitary h),
    CStarRing.norm_mem_unitary_mul A (ginv_mem_unitary h)]

theorem norm_conj_reverse_of_isUnitary (h : ∀ g ∈ l, g.IsUnitary) (A : Op V q) :
    ‖gprod l * A * ginv l‖ = ‖A‖ := by
  rw [CStarRing.norm_mul_mem_unitary (gprod l * A) (ginv_mem_unitary h),
    CStarRing.norm_mem_unitary_mul A (gprod_mem_unitary h)]

/-- The cost of a conjugation by two lists that differ at the marked positions. The case `A = 1`,
`Z = ∅` bounds a ratio. -/
theorem norm_conj_reached_le {c c' : ι → ℝ} (hA : SupportedOn Z A)
    (hS : ∀ i ∈ m, (G i).supp ⊆ S i) (hS' : ∀ i ∈ m, (G' i).supp ⊆ S i)
    (h : ∀ i ∈ m, ¬ D i → (G i).op = (G' i).op)
    (hc : ∀ i ∈ reached S D m Z, (G i).CostLE (c i))
    (hc' : ∀ i ∈ reached S D m Z, (G' i).CostLE (c' i)) :
    ‖ginv (m.map G) * A * gprod (m.map G')‖ ≤
      ‖A‖ * Real.exp ((reached S D m Z).map fun i => c i + c' i).sum := by
  rw [conj_eq_reached hA hS hS' h, List.sum_map_add, Real.exp_add, ← mul_assoc, mul_comm ‖A‖]
  exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (norm_ginv_map_le_exp hc) (norm_nonneg _)))
    (norm_gprod_map_le_exp hc') (norm_nonneg _) (by positivity))

theorem norm_conj_reachedRev_le {c c' : ι → ℝ} (hA : SupportedOn Z A)
    (hS : ∀ i ∈ m, (G i).supp ⊆ S i) (hS' : ∀ i ∈ m, (G' i).supp ⊆ S i)
    (h : ∀ i ∈ m, ¬ D i → (G i).op = (G' i).op)
    (hc : ∀ i ∈ reachedRev S D m Z, (G i).CostLE (c i))
    (hc' : ∀ i ∈ reachedRev S D m Z, (G' i).CostLE (c' i)) :
    ‖gprod (m.map G') * A * ginv (m.map G)‖ ≤
      ‖A‖ * Real.exp ((reachedRev S D m Z).map fun i => c i + c' i).sum := by
  rw [conj_eq_reachedRev hA hS hS' h, List.sum_map_add, add_comm, Real.exp_add, ← mul_assoc,
    mul_comm ‖A‖]
  exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (norm_gprod_map_le_exp hc') (norm_nonneg _)))
    (norm_ginv_map_le_exp hc) (norm_nonneg _) (by positivity))

/-- The cost of the gate `(gprod l') (gprod l)⁻¹`. -/
theorem Gate.costLE_ratioLeft {c c' : ι → ℝ} (hS : ∀ i ∈ m, (G i).supp ⊆ S i)
    (hS' : ∀ i ∈ m, (G' i).supp ⊆ S i) (h : ∀ i ∈ m, ¬ D i → (G i).op = (G' i).op)
    (hc : ∀ i ∈ reachedRev S D m ∅, (G i).CostLE (c i))
    (hc' : ∀ i ∈ reachedRev S D m ∅, (G' i).CostLE (c' i)) :
    (Gate.ratioLeft S D m G G' hS hS' h).CostLE
      ((reachedRev S D m ∅).map fun i => c i + c' i).sum := by
  have h1 := norm_conj_reachedRev_le (SupportedOn.one ∅) hS hS' h hc hc'
  have h2 := norm_conj_reachedRev_le (SupportedOn.one ∅) hS' hS
    (fun i hi hD => (h i hi hD).symm) hc' hc
  simp only [mul_one, add_comm (c' _)] at h1 h2
  have h3 : ∀ x : ℝ, ‖(1 : Op V q)‖ * Real.exp x ≤ Real.exp x := fun x =>
    mul_le_of_le_one_left (Real.exp_pos x).le norm_one_le
  exact ⟨h1.trans (h3 _), h2.trans (h3 _)⟩

theorem Gate.costLE_ratioRight {c c' : ι → ℝ} (hS : ∀ i ∈ m, (G i).supp ⊆ S i)
    (hS' : ∀ i ∈ m, (G' i).supp ⊆ S i) (h : ∀ i ∈ m, ¬ D i → (G i).op = (G' i).op)
    (hc : ∀ i ∈ reached S D m ∅, (G i).CostLE (c i))
    (hc' : ∀ i ∈ reached S D m ∅, (G' i).CostLE (c' i)) :
    (Gate.ratioRight S D m G G' hS hS' h).CostLE
      ((reached S D m ∅).map fun i => c i + c' i).sum := by
  have h1 := norm_conj_reached_le (SupportedOn.one ∅) hS hS' h hc hc'
  have h2 := norm_conj_reached_le (SupportedOn.one ∅) hS' hS
    (fun i hi hD => (h i hi hD).symm) hc' hc
  simp only [mul_one, add_comm (c' _)] at h1 h2
  have h3 : ∀ x : ℝ, ‖(1 : Op V q)‖ * Real.exp x ≤ Real.exp x := fun x =>
    mul_le_of_le_one_left (Real.exp_pos x).le norm_one_le
  exact ⟨h1.trans (h3 _), h2.trans (h3 _)⟩

/-- The total cost in a cone is bounded by the costs of the gates that meet a larger region. -/
theorem sum_hit_le {c : Gate V q → ℝ} {W : Finset V} (hc : ∀ g ∈ l, 0 ≤ c g)
    (hW : cone l Z ⊆ W) : ((hit l Z).map c).sum ≤
      ((l.filter fun g => ¬ Disjoint g.supp W).map c).sum :=
  ((hit_sublist_filter hW).map c).sum_le_sum fun x hx => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
    exact hc g (List.mem_filter.mp hg).1

/-- With a uniform cost only the number of gates in the cone matters. -/
theorem sum_hit_le_length {c : Gate V q → ℝ} {b : ℝ} (hc : ∀ g ∈ hit l Z, c g ≤ b) :
    ((hit l Z).map c).sum ≤ (hit l Z).length * b := by
  have h := List.sum_le_card_nsmul ((hit l Z).map c) b fun x hx => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
    exact hc g hg
  simpa using h

end ConjNorms

section LayeredNorms
variable {L k r : ℕ} [NeZero L] {ls : List (List (Gate (Site L) q))} {Z : Finset (Site L)}
  {A : Op (Site L) q} {c η : ℝ}

theorem IsBranch.costLE (h : IsBranch k r η ls) (hη : 0 ≤ η) :
    ∀ g ∈ ls.flatten, g.CostLE η := fun g hg => Gate.costLE_of_isUnitary_or_size_le (h.2 g hg) hη

/-- The cost of a conjugation by a layered list with cost at most `c` per gate. -/
theorem Layered.norm_conj_le (h : Layered k r ls) (hc : ∀ g ∈ ls.flatten, g.CostLE c)
    (h0 : 0 ≤ c) (hA : SupportedOn Z A) :
    ‖ginv ls.flatten * A * gprod ls.flatten‖ ≤
      ‖A‖ * Real.exp (2 * ((k * (#Z * (2 * (k * r) + 1) ^ 2) : ℕ) * c)) := by
  refine (GibbsDepth.norm_conj_le (c := fun _ => c) hA fun g hg => hc g (mem_of_mem_hit hg)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg A))
  have h1 := sum_hit_le_length (l := ls.flatten) (Z := Z) (c := fun _ => c) fun _ _ => le_rfl
  have h2 : ((hit ls.flatten Z).length : ℝ) * c ≤
      (k * (#Z * (2 * (k * r) + 1) ^ 2) : ℕ) * c :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h.length_hit_le Z)) h0
  linarith

theorem Layered.norm_conj_reverse_le (h : Layered k r ls) (hc : ∀ g ∈ ls.flatten, g.CostLE c)
    (h0 : 0 ≤ c) (hA : SupportedOn Z A) :
    ‖gprod ls.flatten * A * ginv ls.flatten‖ ≤
      ‖A‖ * Real.exp (2 * ((k * (#Z * (2 * (k * r) + 1) ^ 2) : ℕ) * c)) := by
  have h1 : Layered k r ((ls.map List.reverse).reverse.map (List.map Gate.symm)) := by
    refine ⟨by simpa using h.1, fun l hl => ?_⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
    have h2 := h.reverse.2 m hm
    refine ⟨h2.1.map Gate.symm fun _ _ => Subset.rfl, fun g hg => ?_⟩
    obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
    exact h2.2 g' hg'
  have e : ((ls.map List.reverse).reverse.map (List.map Gate.symm)).flatten =
      ls.flatten.reverse.map Gate.symm := by rw [← List.map_flatten, ← List.reverse_flatten]
  have h2 := h1.norm_conj_le (c := c) (fun g hg => by
    rw [e] at hg
    obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
    exact (hc g' (List.mem_reverse.mp hg')).symm) h0 hA
  rwa [e, ← ginv_eq_gprod, ← gprod_eq_ginv] at h2

end LayeredNorms

/-! #### Conjugated gates -/

section Conj
variable {g h : Gate V q} {l l₁ l₂ m : List (Gate V q)}

/-- The gate `(gprod l)⁻¹ g (gprod l)`, on the cone of the support of `g`. -/
@[simps] def Gate.conj (l : List (Gate V q)) (g : Gate V q) : Gate V q where
  supp := cone l g.supp
  op := ginv l * g.op * gprod l
  inv := ginv l * g.inv * gprod l
  supp_op := supportedOn_conj l g.supp_op
  supp_inv := supportedOn_conj l g.supp_inv
  op_inv := by
    simp only [mul_assoc, gprod_mul_ginv_mul]
    rw [← mul_assoc g.op, g.op_inv, one_mul, ginv_mul_gprod]
  inv_op := by
    simp only [mul_assoc, gprod_mul_ginv_mul]
    rw [← mul_assoc g.inv, g.inv_op, one_mul, ginv_mul_gprod]

/-- The gate `(gprod l) g (gprod l)⁻¹`, on the cone of the support of `g` for the list read from
its last gate. -/
@[simps] def Gate.push (l : List (Gate V q)) (g : Gate V q) : Gate V q where
  supp := cone l.reverse g.supp
  op := gprod l * g.op * ginv l
  inv := gprod l * g.inv * ginv l
  supp_op := supportedOn_conj_reverse l g.supp_op
  supp_inv := supportedOn_conj_reverse l g.supp_inv
  op_inv := by
    simp only [mul_assoc, ginv_mul_gprod_mul]
    rw [← mul_assoc g.op, g.op_inv, one_mul, gprod_mul_ginv]
  inv_op := by
    simp only [mul_assoc, ginv_mul_gprod_mul]
    rw [← mul_assoc g.inv, g.inv_op, one_mul, gprod_mul_ginv]

theorem Gate.push_eq_conj (l : List (Gate V q)) (g : Gate V q) :
    Gate.push l g = Gate.conj (l.reverse.map Gate.symm) g := by
  ext1
  · exact (cone_map_of_supp_eq Gate.symm (fun _ => rfl) _ _).symm
  · rw [Gate.push_op, Gate.conj_op, ← ginv_eq_gprod, ← gprod_eq_ginv]
  · rw [Gate.push_inv, Gate.conj_inv, ← ginv_eq_gprod, ← gprod_eq_ginv]

@[simp] theorem Gate.conj_nil (g : Gate V q) : Gate.conj [] g = g := by ext1 <;> simp

@[simp] theorem Gate.push_nil (g : Gate V q) : Gate.push [] g = g := by ext1 <;> simp

theorem Gate.conj_append (l₁ l₂ : List (Gate V q)) (g : Gate V q) :
    Gate.conj (l₁ ++ l₂) g = Gate.conj l₂ (Gate.conj l₁ g) := by
  ext1
  · exact cone_append _ _ _
  · simp only [Gate.conj_op, gprod_append, ginv_append, mul_assoc]
  · simp only [Gate.conj_inv, gprod_append, ginv_append, mul_assoc]

theorem Gate.push_append (l₁ l₂ : List (Gate V q)) (g : Gate V q) :
    Gate.push (l₁ ++ l₂) g = Gate.push l₁ (Gate.push l₂ g) := by
  ext1
  · simp only [Gate.push_supp, List.reverse_append, cone_append]
  · simp only [Gate.push_op, gprod_append, ginv_append, mul_assoc]
  · simp only [Gate.push_inv, gprod_append, ginv_append, mul_assoc]

/-- Moving a gate to the right through a list conjugates it. -/
theorem Gate.op_mul_gprod (g : Gate V q) (l : List (Gate V q)) :
    g.op * gprod l = gprod l * (Gate.conj l g).op := by
  simp only [Gate.conj_op, mul_assoc, gprod_mul_ginv_mul]

/-- Moving a gate to the left through a list conjugates it. -/
theorem Gate.gprod_mul_op (l : List (Gate V q)) (g : Gate V q) :
    gprod l * g.op = (Gate.push l g).op * gprod l := by
  simp only [Gate.push_op, mul_ginv_mul_gprod]

/-- Gates that miss the support of `g` do not change it. -/
theorem Gate.conj_eq_self (h : ∀ g' ∈ l, Disjoint g'.supp g.supp) : Gate.conj l g = g := by
  have h1 : cone l g.supp = g.supp := by
    induction l with
    | nil => rfl
    | cons g' l ih =>
      rw [cone_cons_of_disjoint (h g' List.mem_cons_self)]
      exact ih fun g'' hg'' => h g'' (List.mem_cons_of_mem g' hg'')
  ext1
  exacts [h1, conj_eq_self_of_disjoint g.supp_op h, conj_eq_self_of_disjoint g.supp_inv h]

theorem Gate.push_eq_self (h : ∀ g' ∈ l, Disjoint g'.supp g.supp) : Gate.push l g = g := by
  rw [Gate.push_eq_conj]
  refine Gate.conj_eq_self fun g' hg' => ?_
  obtain ⟨g'', hg'', rfl⟩ := List.mem_map.mp hg'
  exact h g'' (List.mem_reverse.mp hg'')

/-- Conjugation by a list preserves commutation. -/
theorem Gate.commute_conj (hc : Commute g.op h.op) (l : List (Gate V q)) :
    Commute (Gate.conj l g).op (Gate.conj l h).op := by
  change _ * _ = _ * _
  simp only [Gate.conj_op, mul_assoc, gprod_mul_ginv_mul]
  rw [← mul_assoc g.op, hc.eq, mul_assoc]

theorem Gate.commute_push (hc : Commute g.op h.op) (l : List (Gate V q)) :
    Commute (Gate.push l g).op (Gate.push l h).op := by
  change _ * _ = _ * _
  simp only [Gate.push_op, mul_assoc, ginv_mul_gprod_mul]
  rw [← mul_assoc g.op, hc.eq, mul_assoc]

/-- Conjugating every gate of a list conjugates the product. -/
theorem gprod_map_conj (l m : List (Gate V q)) :
    gprod (m.map (Gate.conj l)) = ginv l * gprod m * gprod l := by
  induction m with
  | nil => simp
  | cons g m ih =>
    rw [List.map_cons, gprod_cons, ih, gprod_cons, Gate.conj_op]
    simp only [mul_assoc, gprod_mul_ginv_mul]

theorem gprod_map_push (l m : List (Gate V q)) :
    gprod (m.map (Gate.push l)) = gprod l * gprod m * ginv l := by
  induction m with
  | nil => simp
  | cons g m ih =>
    rw [List.map_cons, gprod_cons, ih, gprod_cons, Gate.push_op]
    simp only [mul_assoc, ginv_mul_gprod_mul]

theorem Gate.conj_op_sub_one (l : List (Gate V q)) (g : Gate V q) :
    (Gate.conj l g).op - 1 = ginv l * (g.op - 1) * gprod l := by
  rw [mul_sub, sub_mul, mul_one, ginv_mul_gprod]; rfl

theorem Gate.conj_inv_sub_one (l : List (Gate V q)) (g : Gate V q) :
    (Gate.conj l g).inv - 1 = ginv l * (g.inv - 1) * gprod l := by
  rw [mul_sub, sub_mul, mul_one, ginv_mul_gprod]; rfl

theorem Gate.push_op_sub_one (l : List (Gate V q)) (g : Gate V q) :
    (Gate.push l g).op - 1 = gprod l * (g.op - 1) * ginv l := by
  rw [mul_sub, sub_mul, mul_one, gprod_mul_ginv]; rfl

theorem Gate.push_inv_sub_one (l : List (Gate V q)) (g : Gate V q) :
    (Gate.push l g).inv - 1 = gprod l * (g.inv - 1) * ginv l := by
  rw [mul_sub, sub_mul, mul_one, gprod_mul_ginv]; rfl

/-- **The size of a transported weak change** grows by the cost of the gates in its cone. -/
theorem Gate.size_conj_le {c : Gate V q → ℝ} (h : ∀ g' ∈ hit l g.supp, g'.CostLE (c g')) :
    (Gate.conj l g).size ≤ g.size * Real.exp (2 * ((hit l g.supp).map c).sum) := by
  rw [Gate.size, Gate.conj_op_sub_one, Gate.conj_inv_sub_one, Gate.size, add_mul]
  exact add_le_add (norm_conj_le (g.supp_op.sub (SupportedOn.one _)) h)
    (norm_conj_le (g.supp_inv.sub (SupportedOn.one _)) h)

/-- Conjugation by unitary gates preserves the size. -/
theorem Gate.size_conj_of_isUnitary (h : ∀ g' ∈ l, g'.IsUnitary) (g : Gate V q) :
    (Gate.conj l g).size = g.size := by
  rw [Gate.size, Gate.conj_op_sub_one, Gate.conj_inv_sub_one, norm_conj_of_isUnitary h,
    norm_conj_of_isUnitary h, Gate.size]

theorem Gate.size_push_le {c : Gate V q → ℝ}
    (h : ∀ g' ∈ hit l.reverse g.supp, g'.CostLE (c g')) :
    (Gate.push l g).size ≤ g.size * Real.exp (2 * ((hit l.reverse g.supp).map c).sum) := by
  rw [Gate.size, Gate.push_op_sub_one, Gate.push_inv_sub_one, Gate.size, add_mul]
  exact add_le_add (norm_conj_reverse_le (g.supp_op.sub (SupportedOn.one _)) h)
    (norm_conj_reverse_le (g.supp_inv.sub (SupportedOn.one _)) h)

theorem Gate.size_push_of_isUnitary (h : ∀ g' ∈ l, g'.IsUnitary) (g : Gate V q) :
    (Gate.push l g).size = g.size := by
  rw [Gate.push_eq_conj]
  refine Gate.size_conj_of_isUnitary (fun g' hg' => ?_) g
  obtain ⟨g'', hg'', rfl⟩ := List.mem_map.mp hg'
  exact (h g'' (List.mem_reverse.mp hg'')).symm

/-- The size of a transported weak change, for a list of positions with declared supports `S` and
costs that depend on the position. -/
theorem Gate.size_conj_map_le {S : ι → Finset V} {G : ι → Gate V q} {p : List ι} {c : ι → ℝ}
    (hS : ∀ i ∈ p, (G i).supp ⊆ S i)
    (h : ∀ i ∈ reached S (fun _ => False) p g.supp, (G i).CostLE (c i)) :
    (Gate.conj (p.map G) g).size ≤
      g.size * Real.exp (2 * ((reached S (fun _ => False) p g.supp).map c).sum) := by
  have e : ((reached S (fun _ => False) p g.supp).map fun i => c i + c i).sum =
      2 * ((reached S (fun _ => False) p g.supp).map c).sum := by
    rw [List.sum_map_add, two_mul]
  rw [Gate.size, Gate.conj_op_sub_one, Gate.conj_inv_sub_one, Gate.size, add_mul, ← e]
  exact add_le_add
    (norm_conj_reached_le (g.supp_op.sub (SupportedOn.one _)) hS hS (fun _ _ _ => rfl) h h)
    (norm_conj_reached_le (g.supp_inv.sub (SupportedOn.one _)) hS hS (fun _ _ _ => rfl) h h)

theorem Gate.size_push_map_le {S : ι → Finset V} {G : ι → Gate V q} {p : List ι} {c : ι → ℝ}
    (hS : ∀ i ∈ p, (G i).supp ⊆ S i)
    (h : ∀ i ∈ reachedRev S (fun _ => False) p g.supp, (G i).CostLE (c i)) :
    (Gate.push (p.map G) g).size ≤
      g.size * Real.exp (2 * ((reachedRev S (fun _ => False) p g.supp).map c).sum) := by
  have e : ((reachedRev S (fun _ => False) p g.supp).map fun i => c i + c i).sum =
      2 * ((reachedRev S (fun _ => False) p g.supp).map c).sum := by
    rw [List.sum_map_add, two_mul]
  rw [Gate.size, Gate.push_op_sub_one, Gate.push_inv_sub_one, Gate.size, add_mul, ← e]
  exact add_le_add
    (norm_conj_reachedRev_le (g.supp_op.sub (SupportedOn.one _)) hS hS (fun _ _ _ => rfl) h h)
    (norm_conj_reachedRev_le (g.supp_inv.sub (SupportedOn.one _)) hS hS (fun _ _ _ => rfl) h h)

/-- The cost of a transported gate. -/
theorem Gate.CostLE.conj {b : ℝ} {c : Gate V q → ℝ} (hg : g.CostLE b)
    (h : ∀ g' ∈ hit l g.supp, g'.CostLE (c g')) :
    (Gate.conj l g).CostLE (b + 2 * ((hit l g.supp).map c).sum) := by
  rw [Gate.CostLE, Real.exp_add]
  exact ⟨(norm_conj_le g.supp_op h).trans (mul_le_mul_of_nonneg_right hg.1 (Real.exp_pos _).le),
    (norm_conj_le g.supp_inv h).trans (mul_le_mul_of_nonneg_right hg.2 (Real.exp_pos _).le)⟩

theorem Gate.CostLE.push {b : ℝ} {c : Gate V q → ℝ} (hg : g.CostLE b)
    (h : ∀ g' ∈ hit l.reverse g.supp, g'.CostLE (c g')) :
    (Gate.push l g).CostLE (b + 2 * ((hit l.reverse g.supp).map c).sum) := by
  rw [Gate.CostLE, Real.exp_add]
  exact ⟨(norm_conj_reverse_le g.supp_op h).trans
      (mul_le_mul_of_nonneg_right hg.1 (Real.exp_pos _).le),
    (norm_conj_reverse_le g.supp_inv h).trans
      (mul_le_mul_of_nonneg_right hg.2 (Real.exp_pos _).le)⟩

theorem Gate.IsUnitary.conj (hg : g.IsUnitary) (h : ∀ g' ∈ l, g'.IsUnitary) :
    (Gate.conj l g).IsUnitary :=
  mul_mem (mul_mem (ginv_mem_unitary h) hg) (gprod_mem_unitary h)

theorem Gate.IsUnitary.push (hg : g.IsUnitary) (h : ∀ g' ∈ l, g'.IsUnitary) :
    (Gate.push l g).IsUnitary :=
  mul_mem (mul_mem (gprod_mem_unitary h) hg) (ginv_mem_unitary h)

end Conj

/-! #### Telescoping: replacing one gate -/

section Replace
variable {g g' : Gate V q} {E : Op V q}

/-- **Replacing one gate, with the error on the left.** The error is conjugated by the prefix. -/
theorem gprod_replace_left (l₁ l₂ : List (Gate V q)) (hE : g'.op = (1 + E) * g.op) :
    gprod (l₁ ++ g' :: l₂) = (1 + gprod l₁ * E * ginv l₁) * gprod (l₁ ++ g :: l₂) := by
  simp only [gprod_append, gprod_cons, hE, add_mul, one_mul, mul_add, mul_assoc,
    ginv_mul_gprod_mul]

/-- **Replacing one gate, with the error on the right.** The error is conjugated by the suffix. -/
theorem gprod_replace_right (l₁ l₂ : List (Gate V q)) (hE : g'.op = g.op * (1 + E)) :
    gprod (l₁ ++ g' :: l₂) = gprod (l₁ ++ g :: l₂) * (1 + ginv l₂ * E * gprod l₂) := by
  simp only [gprod_append, gprod_cons, hE, add_mul, mul_one, mul_add, mul_assoc,
    gprod_mul_ginv_mul]

theorem gprod_replace_left_sub (l₁ l₂ : List (Gate V q)) (g g' : Gate V q) :
    gprod (l₁ ++ g' :: l₂) =
      (1 + gprod l₁ * ((g'.op - g.op) * g.inv) * ginv l₁) * gprod (l₁ ++ g :: l₂) :=
  gprod_replace_left l₁ l₂ <| by
    rw [add_mul, one_mul, mul_assoc, g.inv_op, mul_one, add_sub_cancel]

/-- Eq. (92): the relative correction on the right is `1 + N⁻¹ g⁻¹ (g' - g) N` for the
suffix `N`. -/
theorem gprod_replace_right_sub (l₁ l₂ : List (Gate V q)) (g g' : Gate V q) :
    gprod (l₁ ++ g' :: l₂) =
      gprod (l₁ ++ g :: l₂) * (1 + ginv l₂ * (g.inv * (g'.op - g.op)) * gprod l₂) :=
  gprod_replace_right l₁ l₂ <| by
    rw [mul_add, mul_one, ← mul_assoc, g.op_inv, one_mul, add_sub_cancel]

/-! The relative change of a gate as a gate: `g' g⁻¹` on the left and `g⁻¹ g'` on the right. -/

theorem Gate.mul_symm_op_mul (g g' : Gate V q) : (g'.mul g.symm).op * g.op = g'.op := by
  rw [Gate.mul_op, mul_assoc]
  exact (congrArg _ g.inv_op).trans (mul_one _)

theorem Gate.op_mul_symm_mul_op (g g' : Gate V q) : g.op * (g.symm.mul g').op = g'.op := by
  rw [Gate.mul_op, ← mul_assoc]
  exact (congrArg (· * g'.op) g.op_inv).trans (one_mul _)

/-- The size of the relative change on the left. -/
theorem Gate.size_mul_symm_le (g g' : Gate V q) :
    (g'.mul g.symm).size ≤ ‖g'.op - g.op‖ * (‖g.inv‖ + ‖g'.inv‖) := by
  have e1 : (g'.mul g.symm).op - 1 = (g'.op - g.op) * g.inv := by
    rw [sub_mul, g.op_inv]; rfl
  have e2 : (g'.mul g.symm).inv - 1 = (g.op - g'.op) * g'.inv := by
    rw [sub_mul, g'.op_inv]; rfl
  rw [Gate.size, e1, e2, mul_add]
  refine add_le_add (norm_mul_le _ _) ((norm_mul_le _ _).trans_eq ?_)
  rw [norm_sub_rev]

/-- The size of the relative change on the right. -/
theorem Gate.size_symm_mul_le (g g' : Gate V q) :
    (g.symm.mul g').size ≤ ‖g'.op - g.op‖ * (‖g.inv‖ + ‖g'.inv‖) := by
  have e1 : (g.symm.mul g').op - 1 = g.inv * (g'.op - g.op) := by
    rw [mul_sub, g.inv_op]; rfl
  have e2 : (g.symm.mul g').inv - 1 = g'.inv * (g.op - g'.op) := by
    rw [mul_sub, g'.inv_op]; rfl
  rw [Gate.size, e1, e2, mul_add]
  refine add_le_add ((norm_mul_le _ _).trans_eq (mul_comm _ _)) ((norm_mul_le _ _).trans_eq ?_)
  rw [norm_sub_rev, mul_comm]

/-- The same with the relative correction as a gate. -/
theorem gprod_replace_left_gate (l₁ l₂ : List (Gate V q)) (g g' : Gate V q) :
    gprod (l₁ ++ g' :: l₂) =
      (Gate.push l₁ (g'.mul g.symm)).op * gprod (l₁ ++ g :: l₂) := by
  simp only [gprod_append, gprod_cons, Gate.push_op, Gate.mul_op, Gate.symm, mul_assoc,
    ginv_mul_gprod_mul]
  rw [← mul_assoc g.inv, g.inv_op, one_mul]

theorem gprod_replace_right_gate (l₁ l₂ : List (Gate V q)) (g g' : Gate V q) :
    gprod (l₁ ++ g' :: l₂) =
      gprod (l₁ ++ g :: l₂) * (Gate.conj l₂ (g.symm.mul g')).op := by
  simp only [gprod_append, gprod_cons, Gate.conj_op, Gate.mul_op, Gate.symm, mul_assoc,
    gprod_mul_ginv_mul]
  rw [← mul_assoc g.op g.inv, g.op_inv, one_mul]

/-- Inserting a gate multiplies the product by the gate, transported to the left. -/
theorem gprod_insert_left (l₁ l₂ : List (Gate V q)) (g : Gate V q) :
    gprod (l₁ ++ g :: l₂) = (Gate.push l₁ g).op * gprod (l₁ ++ l₂) := by
  simp only [gprod_append, gprod_cons, Gate.push_op, mul_assoc, ginv_mul_gprod_mul]

/-- Inserting a gate multiplies the product by the gate, transported to the right. -/
theorem gprod_insert_right (l₁ l₂ : List (Gate V q)) (g : Gate V q) :
    gprod (l₁ ++ g :: l₂) = gprod (l₁ ++ l₂) * (Gate.conj l₂ g).op := by
  simp only [gprod_append, gprod_cons, Gate.conj_op, mul_assoc, gprod_mul_ginv_mul]

end Replace

/-! #### Telescoping: replacing many gates -/

section Move
variable {D : ι → Prop} [DecidablePred D] {G G' E : ι → Gate V q} {l : List ι} {S : ι → Finset V}
  {g : Gate V q} {Z : Finset V} {A : Op V q}

/-- The changes `E i` at the marked positions, each moved to the left through the gates `G j` at
the positions `j` before it. -/
def moveLeft (D : ι → Prop) [DecidablePred D] (G E : ι → Gate V q) : List ι → List (Gate V q)
  | [] => []
  | i :: l => (if D i then [E i] else []) ++ (moveLeft D G E l).map (Gate.push [G i])

/-- The changes `E i` at the marked positions, each moved to the right through the gates `G j` at
the positions `j` after it. -/
def moveRight (D : ι → Prop) [DecidablePred D] (G E : ι → Gate V q) : List ι → List (Gate V q)
  | [] => []
  | i :: l => (if D i then [Gate.conj (l.map G) (E i)] else []) ++ moveRight D G E l

@[simp] theorem moveLeft_nil : moveLeft D G E [] = [] := rfl

@[simp] theorem moveRight_nil : moveRight D G E [] = [] := rfl

theorem moveLeft_cons (i : ι) (l : List ι) : moveLeft D G E (i :: l) =
    (if D i then [E i] else []) ++ (moveLeft D G E l).map (Gate.push [G i]) := rfl

theorem moveRight_cons (i : ι) (l : List ι) : moveRight D G E (i :: l) =
    (if D i then [Gate.conj (l.map G) (E i)] else []) ++ moveRight D G E l := rfl

/-- **Telescoping on the left.** If the marked gates change by factors `E i` on the left, the
product changes by the ordered product of these factors, each moved through the original gates
before it. -/
theorem gprod_eq_moveLeft_mul (hD : ∀ i ∈ l, D i → (G' i).op = (E i).op * (G i).op)
    (h : ∀ i ∈ l, ¬ D i → (G i).op = (G' i).op) :
    gprod (l.map G') = gprod (moveLeft D G E l) * gprod (l.map G) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have ih := ih (fun j hj => hD j (List.mem_cons_of_mem i hj))
      fun j hj => h j (List.mem_cons_of_mem i hj)
    have e : (G' i).op = gprod (if D i then [E i] else []) * (G i).op := by
      split_ifs with hi
      · simpa using hD i List.mem_cons_self hi
      · simpa using (h i List.mem_cons_self hi).symm
    rw [moveLeft_cons, gprod_append, gprod_map_push, gprod_singleton, ginv_singleton,
      List.map_cons, List.map_cons, gprod_cons, gprod_cons, ih, e]
    simp only [mul_assoc]
    rw [← mul_assoc (G i).inv, (G i).inv_op, one_mul]

/-- **Telescoping on the right.** If the marked gates change by factors `E i` on the right, the
product changes by the ordered product of these factors, each moved through the original gates
after it. -/
theorem gprod_eq_mul_moveRight (hD : ∀ i ∈ l, D i → (G' i).op = (G i).op * (E i).op)
    (h : ∀ i ∈ l, ¬ D i → (G i).op = (G' i).op) :
    gprod (l.map G') = gprod (l.map G) * gprod (moveRight D G E l) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have ih := ih (fun j hj => hD j (List.mem_cons_of_mem i hj))
      fun j hj => h j (List.mem_cons_of_mem i hj)
    have e : (G' i).op * gprod (l.map G) = (G i).op * gprod (l.map G) *
        gprod (if D i then [Gate.conj (l.map G) (E i)] else []) := by
      split_ifs with hi
      · rw [hD i List.mem_cons_self hi, gprod_singleton, mul_assoc, Gate.op_mul_gprod, mul_assoc]
      · rw [← h i List.mem_cons_self hi, gprod_nil, mul_one]
    rw [moveRight_cons, gprod_append, List.map_cons, List.map_cons, gprod_cons, gprod_cons, ih,
      ← mul_assoc, e]
    simp only [mul_assoc]

theorem mem_moveLeft : g ∈ moveLeft D G E l ↔
    ∃ l₁ i l₂, l = l₁ ++ i :: l₂ ∧ D i ∧ g = Gate.push (l₁.map G) (E i) := by
  induction l generalizing g with
  | nil =>
    exact ⟨fun h => absurd h List.not_mem_nil, fun ⟨_, _, _, h, _⟩ =>
      absurd (List.append_eq_nil_iff.mp h.symm).2 (List.cons_ne_nil _ _)⟩
  | cons j l ih =>
    rw [moveLeft_cons, List.mem_append, List.mem_map]
    constructor
    · rintro (h | ⟨g', hg', rfl⟩)
      · split_ifs at h with hj
        · exact ⟨[], j, l, rfl, hj, (List.mem_singleton.mp h).trans (Gate.push_nil _).symm⟩
        · exact absurd h List.not_mem_nil
      · obtain ⟨l₁, i, l₂, rfl, hi, rfl⟩ := ih.mp hg'
        exact ⟨j :: l₁, i, l₂, rfl, hi, (Gate.push_append [G j] (l₁.map G) (E i)).symm⟩
    · rintro ⟨l₁, i, l₂, h1, hi, rfl⟩
      cases l₁ with
      | nil =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj h1
        rw [if_pos hi, List.map_nil, Gate.push_nil]
        exact Or.inl (List.mem_singleton_self _)
      | cons j' l₁ =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj h1
        exact Or.inr ⟨Gate.push (l₁.map G) (E i), ih.mpr ⟨l₁, i, l₂, rfl, hi, rfl⟩,
          (Gate.push_append [G j] (l₁.map G) (E i)).symm⟩

theorem mem_moveRight : g ∈ moveRight D G E l ↔
    ∃ l₁ i l₂, l = l₁ ++ i :: l₂ ∧ D i ∧ g = Gate.conj (l₂.map G) (E i) := by
  induction l with
  | nil =>
    exact ⟨fun h => absurd h List.not_mem_nil, fun ⟨_, _, _, h, _⟩ =>
      absurd (List.append_eq_nil_iff.mp h.symm).2 (List.cons_ne_nil _ _)⟩
  | cons j l ih =>
    rw [moveRight_cons, List.mem_append, ih]
    constructor
    · rintro (h | ⟨l₁, i, l₂, rfl, hi, rfl⟩)
      · split_ifs at h with hj
        · exact ⟨[], j, l, rfl, hj, List.mem_singleton.mp h⟩
        · exact absurd h List.not_mem_nil
      · exact ⟨j :: l₁, i, l₂, rfl, hi, rfl⟩
    · rintro ⟨l₁, i, l₂, h1, hi, rfl⟩
      cases l₁ with
      | nil =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj h1
        rw [if_pos hi]
        exact Or.inl (List.mem_singleton_self _)
      | cons j' l₁ =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj h1
        exact Or.inr ⟨l₁, i, l₂, rfl, hi, rfl⟩

theorem moveLeft_append (l₁ l₂ : List ι) : moveLeft D G E (l₁ ++ l₂) =
    moveLeft D G E l₁ ++ (moveLeft D G E l₂).map (Gate.push (l₁.map G)) := by
  induction l₁ with
  | nil =>
    have e : Gate.push ([] : List (Gate V q)) = id := funext Gate.push_nil
    simp [e]
  | cons i l ih =>
    rw [List.cons_append, moveLeft_cons, ih, moveLeft_cons, List.map_append, List.map_map,
      List.append_assoc]
    congr 3
    funext g
    exact (Gate.push_append [G i] (l.map G) g).symm

theorem moveRight_append (l₁ l₂ : List ι) : moveRight D G E (l₁ ++ l₂) =
    (moveRight D G E l₁).map (Gate.conj (l₂.map G)) ++ moveRight D G E l₂ := by
  induction l₁ with
  | nil => simp
  | cons i l ih =>
    rw [List.cons_append, moveRight_cons, ih, moveRight_cons, List.map_append, List.map_append,
      List.append_assoc]
    congr 1
    split_ifs
    · rw [List.map_singleton, Gate.conj_append]
    · rfl

/-- Inside a disjoint layer the changes do not move. -/
theorem moveLeft_eq_map (h : l.Pairwise fun i j => Disjoint (S i) (S j))
    (hG : ∀ i ∈ l, (G i).supp ⊆ S i) (hE : ∀ i ∈ l, D i → (E i).supp ⊆ S i) :
    moveLeft D G E l = (l.filter fun i => D i).map E := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.pairwise_cons] at h
    have h1 : (moveLeft D G E l).map (Gate.push [G i]) = moveLeft D G E l := by
      rw [ih h.2 (fun j hj => hG j (List.mem_cons_of_mem i hj))
        fun j hj => hE j (List.mem_cons_of_mem i hj), List.map_map]
      refine List.map_congr_left fun j hj => Gate.push_eq_self fun g' hg' => ?_
      have hj' := List.mem_filter.mp hj
      rw [List.mem_singleton.mp hg']
      exact disjoint_of_subset_left (hG i List.mem_cons_self) (disjoint_of_subset_right
        (hE j (List.mem_cons_of_mem i hj'.1) (by simpa using hj'.2)) (h.1 j hj'.1))
    rw [moveLeft_cons, h1, ih h.2 (fun j hj => hG j (List.mem_cons_of_mem i hj))
      fun j hj => hE j (List.mem_cons_of_mem i hj)]
    by_cases hi : D i <;> simp [hi]

theorem moveRight_eq_map (h : l.Pairwise fun i j => Disjoint (S i) (S j))
    (hG : ∀ i ∈ l, (G i).supp ⊆ S i) (hE : ∀ i ∈ l, D i → (E i).supp ⊆ S i) :
    moveRight D G E l = (l.filter fun i => D i).map E := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.pairwise_cons] at h
    rw [moveRight_cons, ih h.2 (fun j hj => hG j (List.mem_cons_of_mem i hj))
      fun j hj => hE j (List.mem_cons_of_mem i hj)]
    by_cases hi : D i
    · have h1 : Gate.conj (l.map G) (E i) = E i := Gate.conj_eq_self fun g' hg' => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg'
        exact disjoint_of_subset_left (hG j (List.mem_cons_of_mem i hj))
          (disjoint_of_subset_right (hE i List.mem_cons_self hi) (h.1 j hj).symm)
      simp [hi, h1]
    · simp [hi]

theorem GateCalculus.map_mapIdx {α β γ : Type*} (f : ℕ → α → β) (g : β → γ) (l : List α) :
    (l.mapIdx f).map g = l.mapIdx fun k a => g (f k a) := by
  refine List.ext_getElem? fun k => ?_
  rw [List.getElem?_map, List.getElem?_mapIdx, List.getElem?_mapIdx, Option.map_map]
  rfl

/-- **Layers of transported changes.** For disjoint layers all changes of one layer are moved
through the same gates, those of the layers before it. In particular they still commute. -/
theorem moveLeft_flatten {ls : List (List ι)}
    (h : ∀ m ∈ ls, m.Pairwise fun i j => Disjoint (S i) (S j))
    (hG : ∀ i ∈ ls.flatten, (G i).supp ⊆ S i) (hE : ∀ i ∈ ls.flatten, D i → (E i).supp ⊆ S i) :
    moveLeft D G E ls.flatten = (ls.mapIdx fun k m => (m.filter fun i => D i).map fun i =>
      Gate.push ((ls.take k).flatten.map G) (E i)).flatten := by
  induction ls with
  | nil => rfl
  | cons m ls ih =>
    rw [List.flatten_cons] at hG hE
    rw [List.flatten_cons, moveLeft_append, moveLeft_eq_map (h m List.mem_cons_self)
      (fun i hi => hG i (List.mem_append_left _ hi))
      (fun i hi => hE i (List.mem_append_left _ hi)),
      ih (fun m' hm' => h m' (List.mem_cons_of_mem m hm'))
        (fun i hi => hG i (List.mem_append_right _ hi))
        (fun i hi => hE i (List.mem_append_right _ hi)),
      List.mapIdx_cons, List.flatten_cons, List.map_flatten, GateCalculus.map_mapIdx]
    congr 1
    · exact List.map_congr_left fun i _ => by simp
    · congr 2
      funext k m'
      rw [List.map_map]
      refine List.map_congr_left fun i _ => ?_
      rw [List.take_succ_cons, List.flatten_cons, List.map_append, Gate.push_append]
      rfl

theorem moveRight_flatten {ls : List (List ι)}
    (h : ∀ m ∈ ls, m.Pairwise fun i j => Disjoint (S i) (S j))
    (hG : ∀ i ∈ ls.flatten, (G i).supp ⊆ S i) (hE : ∀ i ∈ ls.flatten, D i → (E i).supp ⊆ S i) :
    moveRight D G E ls.flatten = (ls.mapIdx fun k m => (m.filter fun i => D i).map fun i =>
      Gate.conj ((ls.drop (k + 1)).flatten.map G) (E i)).flatten := by
  induction ls with
  | nil => rfl
  | cons m ls ih =>
    rw [List.flatten_cons] at hG hE
    rw [List.flatten_cons, moveRight_append, moveRight_eq_map (h m List.mem_cons_self)
      (fun i hi => hG i (List.mem_append_left _ hi))
      (fun i hi => hE i (List.mem_append_left _ hi)),
      ih (fun m' hm' => h m' (List.mem_cons_of_mem m hm'))
        (fun i hi => hG i (List.mem_append_right _ hi))
        (fun i hi => hE i (List.mem_append_right _ hi)),
      List.mapIdx_cons, List.flatten_cons, List.map_map]
    rfl

theorem length_moveLeft (l : List ι) :
    (moveLeft D G E l).length = (l.filter fun i => D i).length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [moveLeft_cons, List.length_append, List.length_map, ih]
    by_cases hi : D i <;> simp [hi, add_comm]

theorem length_moveRight (l : List ι) :
    (moveRight D G E l).length = (l.filter fun i => D i).length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [moveRight_cons, List.length_append, ih]
    by_cases hi : D i <;> simp [hi, add_comm]

/-- The total size of the transported changes, from a bound for each of them. -/
theorem sum_size_moveLeft_le {b : ι → ℝ} (hb : ∀ l₁ i l₂, l = l₁ ++ i :: l₂ → D i →
    (Gate.push (l₁.map G) (E i)).size ≤ b i) :
    ((moveLeft D G E l).map Gate.size).sum ≤ ((l.filter fun i => D i).map b).sum := by
  suffices h : ∀ p : List (Gate V q), (∀ l₁ i l₂, l = l₁ ++ i :: l₂ → D i →
      (Gate.push p (Gate.push (l₁.map G) (E i))).size ≤ b i) →
      (((moveLeft D G E l).map (Gate.push p)).map Gate.size).sum ≤
        ((l.filter fun i => D i).map b).sum by
    have h1 := h [] fun l₁ i l₂ h1 h2 => by simpa using hb l₁ i l₂ h1 h2
    have e : Gate.push ([] : List (Gate V q)) = id := funext Gate.push_nil
    rwa [e, List.map_id] at h1
  clear hb
  induction l with
  | nil => simp
  | cons i l ih =>
    intro p hp
    have h1 := ih (p ++ [G i]) fun l₁ j l₂ h1 h2 => by
      have h3 := hp (i :: l₁) j l₂ (by rw [h1, List.cons_append]) h2
      rwa [List.map_cons, ← List.singleton_append, Gate.push_append, ← Gate.push_append p] at h3
    have e : (moveLeft D G E l).map (Gate.push (p ++ [G i])) =
        ((moveLeft D G E l).map (Gate.push [G i])).map (Gate.push p) := by
      rw [List.map_map]
      exact List.map_congr_left fun g _ => Gate.push_append p [G i] g
    rw [e] at h1
    rw [moveLeft_cons, List.map_append, List.map_append, List.sum_append]
    by_cases hi : D i
    · have h2 := hp [] i l rfl hi
      rw [List.map_nil, Gate.push_nil] at h2
      simpa [hi] using add_le_add h2 h1
    · simpa [hi] using h1

theorem sum_size_moveRight_le {b : ι → ℝ} (hb : ∀ l₁ i l₂, l = l₁ ++ i :: l₂ → D i →
    (Gate.conj (l₂.map G) (E i)).size ≤ b i) :
    ((moveRight D G E l).map Gate.size).sum ≤ ((l.filter fun i => D i).map b).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have h1 := ih fun l₁ j l₂ h1 h2 => hb (i :: l₁) j l₂ (by rw [h1, List.cons_append]) h2
    rw [moveRight_cons, List.map_append, List.sum_append]
    by_cases hi : D i
    · simpa [hi] using add_le_add (hb [] i l rfl hi) h1
    · simpa [hi] using h1

/-- **The ratio of two lists is a weak change.** Its size is controlled by the sizes of the changes
at the marked positions, each transported through the gates before it. -/
theorem Gate.size_ratioLeft_le {b : ι → ℝ} (hS : ∀ i ∈ l, (G i).supp ⊆ S i)
    (hS' : ∀ i ∈ l, (G' i).supp ⊆ S i) (h : ∀ i ∈ l, ¬ D i → (G i).op = (G' i).op)
    (hD : ∀ i ∈ l, D i → (G' i).op = (E i).op * (G i).op)
    (hb : ∀ l₁ i l₂, l = l₁ ++ i :: l₂ → D i → (Gate.push (l₁.map G) (E i)).size ≤ b i) :
    (Gate.ratioLeft S D l G G' hS hS' h).size ≤
      Real.exp ((l.filter fun i => D i).map b).sum - 1 := by
  have e1 : (Gate.ratioLeft S D l G G' hS hS' h).op = (Gate.ofList (moveLeft D G E l)).op := by
    rw [Gate.ratioLeft_op, gprod_eq_moveLeft_mul hD h, mul_gprod_mul_ginv, Gate.ofList_op]
  have e2 := Gate.inv_eq_of_op_eq e1
  have h1 := Gate.size_ofList_le (moveLeft D G E l)
  rw [Gate.size, ← e1, ← e2] at h1
  exact h1.trans (sub_le_sub_right (Real.exp_le_exp.mpr (sum_size_moveLeft_le hb)) 1)

theorem Gate.size_ratioRight_le {b : ι → ℝ} (hS : ∀ i ∈ l, (G i).supp ⊆ S i)
    (hS' : ∀ i ∈ l, (G' i).supp ⊆ S i) (h : ∀ i ∈ l, ¬ D i → (G i).op = (G' i).op)
    (hD : ∀ i ∈ l, D i → (G' i).op = (G i).op * (E i).op)
    (hb : ∀ l₁ i l₂, l = l₁ ++ i :: l₂ → D i → (Gate.conj (l₂.map G) (E i)).size ≤ b i) :
    (Gate.ratioRight S D l G G' hS hS' h).size ≤
      Real.exp ((l.filter fun i => D i).map b).sum - 1 := by
  have e1 : (Gate.ratioRight S D l G G' hS hS' h).op = (Gate.ofList (moveRight D G E l)).op := by
    rw [Gate.ratioRight_op, gprod_eq_mul_moveRight hD h, ginv_mul_gprod_mul, Gate.ofList_op]
  have e2 := Gate.inv_eq_of_op_eq e1
  have h1 := Gate.size_ofList_le (moveRight D G E l)
  rw [Gate.size, ← e1, ← e2] at h1
  exact h1.trans (sub_le_sub_right (Real.exp_le_exp.mpr (sum_size_moveRight_le hb)) 1)

/-- **The ratio of two lists is a weak change**, in terms of costs. If the gates in the cone of
every change `E i` have total cost at most `K`, transport increases the sizes by at most
`e^(2K)`. -/
theorem Gate.size_ratioLeft_le_of_cost {c : ι → ℝ} {K : ℝ} (hS : ∀ i ∈ l, (G i).supp ⊆ S i)
    (hS' : ∀ i ∈ l, (G' i).supp ⊆ S i) (h : ∀ i ∈ l, ¬ D i → (G i).op = (G' i).op)
    (hD : ∀ i ∈ l, D i → (G' i).op = (E i).op * (G i).op)
    (hc : ∀ i ∈ l, (G i).CostLE (c i)) (h0 : ∀ i ∈ l, 0 ≤ c i)
    (hK : ∀ i ∈ l, D i → ((reachedRev S (fun _ => False) l (E i).supp).map c).sum ≤ K) :
    (Gate.ratioLeft S D l G G' hS hS' h).size ≤ Real.exp
      (((l.filter fun i => D i).map fun i => (E i).size).sum * Real.exp (2 * K)) - 1 := by
  rw [← List.sum_map_mul_right]
  refine Gate.size_ratioLeft_le (E := E) hS hS' h hD fun l₁ i l₂ hl hi => ?_
  have hs : l₁.Sublist l := hl ▸ List.sublist_append_left l₁ (i :: l₂)
  have hs' := reachedRev_sublist_reachedRev (S := S) (D := fun _ => False) (D' := fun _ => False)
    (Z := (E i).supp) hs Subset.rfl (fun _ _ => Subset.rfl) fun _ _ => id
  refine (Gate.size_push_map_le (S := S) (c := c) (fun j hj => hS j (hs.subset hj))
    fun j hj => hc j (hs.subset ((reachedRev_sublist _ _ _ _).subset hj))).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (E i).size_nonneg)
  have h1 := (hs'.map c).sum_le_sum fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    exact h0 j ((reachedRev_sublist _ _ _ _).subset hj)
  have h2 := hK i (hl ▸ List.mem_append_right l₁ List.mem_cons_self) hi
  linarith

theorem Gate.size_ratioRight_le_of_cost {c : ι → ℝ} {K : ℝ} (hS : ∀ i ∈ l, (G i).supp ⊆ S i)
    (hS' : ∀ i ∈ l, (G' i).supp ⊆ S i) (h : ∀ i ∈ l, ¬ D i → (G i).op = (G' i).op)
    (hD : ∀ i ∈ l, D i → (G' i).op = (G i).op * (E i).op)
    (hc : ∀ i ∈ l, (G i).CostLE (c i)) (h0 : ∀ i ∈ l, 0 ≤ c i)
    (hK : ∀ i ∈ l, D i → ((reached S (fun _ => False) l (E i).supp).map c).sum ≤ K) :
    (Gate.ratioRight S D l G G' hS hS' h).size ≤ Real.exp
      (((l.filter fun i => D i).map fun i => (E i).size).sum * Real.exp (2 * K)) - 1 := by
  rw [← List.sum_map_mul_right]
  refine Gate.size_ratioRight_le (E := E) hS hS' h hD fun l₁ i l₂ hl hi => ?_
  have hs : l₂.Sublist l := hl ▸ ((List.sublist_cons_self i l₂).trans
    (List.sublist_append_right l₁ (i :: l₂)))
  have hs' := reached_sublist_reached (S := S) (D := fun _ => False) (D' := fun _ => False)
    (Z := (E i).supp) hs Subset.rfl (fun _ _ => Subset.rfl) fun _ _ => id
  refine (Gate.size_conj_map_le (S := S) (c := c) (fun j hj => hS j (hs.subset hj))
    fun j hj => hc j (hs.subset ((reached_sublist _ _ _ _).subset hj))).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (E i).size_nonneg)
  have h1 := (hs'.map c).sum_le_sum fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    exact h0 j ((reached_sublist _ _ _ _).subset hj)
  have h2 := hK i (hl ▸ List.mem_append_right l₁ List.mem_cons_self) hi
  linarith

/-- **Telescoping a transported operator.** If the marked gates of a list change by factors `E i` on
the left, the transported operator changes by at most the total size of the factors in the cone,
each moved through the gates before it. -/
theorem norm_conj_reverse_sub_conj_le {b : ι → ℝ} (hA : SupportedOn Z A)
    (hS : ∀ i ∈ l, (G i).supp ⊆ S i) (hS' : ∀ i ∈ l, (G' i).supp ⊆ S i)
    (h : ∀ i ∈ l, ¬ D i → (G i).op = (G' i).op)
    (hD : ∀ i ∈ l, D i → (G' i).op = (E i).op * (G i).op)
    (hb : ∀ l₁ i l₂, reachedRev S (fun _ => False) l Z = l₁ ++ i :: l₂ → D i →
      (Gate.push (l₁.map G) (E i)).size ≤ b i) :
    ‖gprod (l.map G') * A * ginv (l.map G') - gprod (l.map G) * A * ginv (l.map G)‖ ≤
      ‖gprod (l.map G) * A * ginv (l.map G)‖ * (Real.exp
        (((reachedRev S (fun _ => False) l Z).filter fun i => D i).map b).sum - 1) := by
  rw [conj_eq_reachedRev (D := fun _ => False) hA hS hS fun _ _ _ => rfl,
    conj_eq_reachedRev (D := fun _ => False) hA hS' hS' fun _ _ _ => rfl]
  set m := reachedRev S (fun _ => False) l Z with hm
  have hml : ∀ i ∈ m, i ∈ l := fun i hi => (reachedRev_sublist _ _ _ _).subset hi
  have e1 := gprod_eq_moveLeft_mul (fun i hi => hD i (hml i hi)) fun i hi => h i (hml i hi)
  have e2 : ginv (m.map G') = ginv (m.map G) * ginv (moveLeft D G E m) := by
    rw [← ginv_append]; exact ginv_congr (e1.trans (gprod_append _ _).symm)
  have e3 : gprod (m.map G') * A * ginv (m.map G') = gprod (moveLeft D G E m) *
      (gprod (m.map G) * A * ginv (m.map G)) * ginv (moveLeft D G E m) := by
    rw [e1, e2]; simp only [mul_assoc]
  rw [e3]
  refine (norm_conj_reverse_sub_le _ _).trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (Real.exp_le_exp.mpr (sum_size_moveLeft_le hb)) 1) (norm_nonneg _))

/-- The same for `(gprod l)⁻¹ A (gprod l)` and factors `E i` on the right. -/
theorem norm_conj_sub_conj_le {b : ι → ℝ} (hA : SupportedOn Z A)
    (hS : ∀ i ∈ l, (G i).supp ⊆ S i) (hS' : ∀ i ∈ l, (G' i).supp ⊆ S i)
    (h : ∀ i ∈ l, ¬ D i → (G i).op = (G' i).op)
    (hD : ∀ i ∈ l, D i → (G' i).op = (G i).op * (E i).op)
    (hb : ∀ l₁ i l₂, reached S (fun _ => False) l Z = l₁ ++ i :: l₂ → D i →
      (Gate.conj (l₂.map G) (E i)).size ≤ b i) :
    ‖ginv (l.map G') * A * gprod (l.map G') - ginv (l.map G) * A * gprod (l.map G)‖ ≤
      ‖ginv (l.map G) * A * gprod (l.map G)‖ * (Real.exp
        (((reached S (fun _ => False) l Z).filter fun i => D i).map b).sum - 1) := by
  rw [conj_eq_reached (D := fun _ => False) hA hS hS fun _ _ _ => rfl,
    conj_eq_reached (D := fun _ => False) hA hS' hS' fun _ _ _ => rfl]
  set m := reached S (fun _ => False) l Z with hm
  have hml : ∀ i ∈ m, i ∈ l := fun i hi => (reached_sublist _ _ _ _).subset hi
  have e1 := gprod_eq_mul_moveRight (fun i hi => hD i (hml i hi)) fun i hi => h i (hml i hi)
  have e2 : ginv (m.map G') = ginv (moveRight D G E m) * ginv (m.map G) := by
    rw [← ginv_append]; exact ginv_congr (e1.trans (gprod_append _ _).symm)
  have e3 : ginv (m.map G') * A * gprod (m.map G') = ginv (moveRight D G E m) *
      (ginv (m.map G) * A * gprod (m.map G)) * gprod (moveRight D G E m) := by
    rw [e1, e2]; simp only [mul_assoc]
  rw [e3]
  refine (norm_conj_sub_le _ _).trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (Real.exp_le_exp.mpr (sum_size_moveRight_le hb)) 1) (norm_nonneg _))

/-! #### Collecting the marked gates of a list on one side

With placeholders at the marked positions, telescoping moves all marked gates of a list to one
side. For instance, the weak changes of a branch product can be moved past its unitary gates. -/

/-- The gates of a list with placeholders at the marked positions. -/
def idleAt (D : ι → Prop) [DecidablePred D] (G : ι → Gate V q) (i : ι) : Gate V q :=
  if D i then Gate.idle ∅ else G i

theorem gprod_map_idleAt (l : List ι) :
    gprod (l.map (idleAt D G)) = gprod ((l.filter fun i => ¬ D i).map G) := by
  rw [← gprod_map_idle (fun i => decide (¬ D i)) (fun _ => ∅) G l]
  refine congrArg gprod (List.map_congr_left fun i _ => ?_)
  by_cases hi : D i <;> simp [idleAt, hi]

theorem hit_map_idleAt (l : List ι) (Z : Finset V) :
    hit (l.map (idleAt D G)) Z = hit ((l.filter fun i => ¬ D i).map G) Z := by
  induction l generalizing Z with
  | nil => rfl
  | cons i l ih =>
    by_cases hi : D i
    · rw [List.map_cons, List.filter_cons_of_neg (by simp [hi]), hit_cons_of_disjoint, ih]
      simp [idleAt, hi, Gate.idle]
    · have e : idleAt D G i = G i := if_neg hi
      rw [List.map_cons, List.filter_cons_of_pos (by simp [hi]), List.map_cons, e]
      simp only [hit, ih]

theorem cone_map_idleAt (l : List ι) (Z : Finset V) :
    cone (l.map (idleAt D G)) Z = cone ((l.filter fun i => ¬ D i).map G) Z := by
  rw [cone_eq_union, hit_map_idleAt, ← cone_eq_union]

/-- Placeholders do not act on transported gates. -/
theorem Gate.conj_map_idleAt (l : List ι) (g : Gate V q) :
    Gate.conj (l.map (idleAt D G)) g = Gate.conj ((l.filter fun i => ¬ D i).map G) g := by
  ext1
  · exact cone_map_idleAt l g.supp
  · rw [Gate.conj_op, Gate.conj_op, gprod_map_idleAt, ginv_congr (gprod_map_idleAt l)]
  · rw [Gate.conj_inv, Gate.conj_inv, gprod_map_idleAt, ginv_congr (gprod_map_idleAt l)]

theorem Gate.push_map_idleAt (l : List ι) (g : Gate V q) :
    Gate.push (l.map (idleAt D G)) g = Gate.push ((l.filter fun i => ¬ D i).map G) g := by
  ext1
  · rw [Gate.push_supp, Gate.push_supp, ← List.map_reverse, cone_map_idleAt, List.filter_reverse,
      List.map_reverse]
  · rw [Gate.push_op, Gate.push_op, gprod_map_idleAt, ginv_congr (gprod_map_idleAt l)]
  · rw [Gate.push_inv, Gate.push_inv, gprod_map_idleAt, ginv_congr (gprod_map_idleAt l)]

/-- **Collecting the marked gates on the left.** They are moved through the unmarked gates before
them. The members of the new list are described by `mem_moveLeft` and `Gate.push_map_idleAt`. -/
theorem gprod_eq_marked_mul_unmarked (D : ι → Prop) [DecidablePred D] (G : ι → Gate V q)
    (l : List ι) : gprod (l.map G) =
      gprod (moveLeft D (idleAt D G) G l) * gprod ((l.filter fun i => ¬ D i).map G) := by
  rw [← gprod_map_idleAt]
  refine gprod_eq_moveLeft_mul (fun i _ hi => ?_) fun i _ hi => ?_
  · rw [idleAt, if_pos hi]; exact (mul_one _).symm
  · rw [idleAt, if_neg hi]

/-- **Collecting the marked gates on the right.** They are moved through the unmarked gates after
them. -/
theorem gprod_eq_unmarked_mul_marked (D : ι → Prop) [DecidablePred D] (G : ι → Gate V q)
    (l : List ι) : gprod (l.map G) =
      gprod ((l.filter fun i => ¬ D i).map G) * gprod (moveRight D (idleAt D G) G l) := by
  rw [← gprod_map_idleAt]
  refine gprod_eq_mul_moveRight (fun i _ hi => ?_) fun i _ hi => ?_
  · rw [idleAt, if_pos hi]; exact (one_mul _).symm
  · rw [idleAt, if_neg hi]

end Move

/-! ### 6. Layering -/

section Layering

/-! #### Layers from a level function -/

/-- The positions of a list, sorted into `k` layers by their level. -/
def levelLayers (lev : ι → ℕ) (k : ℕ) (l : List ι) : List (List ι) :=
  (List.range k).map fun a => l.filter fun i => lev i = a

variable {lev : ι → ℕ} {k : ℕ} {l : List ι}

theorem length_levelLayers (lev : ι → ℕ) (k : ℕ) (l : List ι) :
    (levelLayers lev k l).length = k := by simp [levelLayers]

theorem mem_levelLayers {m : List ι} (h : m ∈ levelLayers lev k l) :
    m.Sublist l ∧ ∃ a, ∀ i ∈ m, lev i = a := by
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp h
  exact ⟨List.filter_sublist, a, fun i hi => by simpa using (List.mem_filter.mp hi).2⟩

namespace GateCalculus

/-- The last level can be split off. -/
theorem levelLayers_succ (h : ∀ i ∈ l, lev i < k + 1) : (levelLayers lev (k + 1) l).flatten =
    (levelLayers lev k (l.filter fun i => decide (lev i < k))).flatten ++
      l.filter fun i => !decide (lev i < k) := by
  rw [levelLayers, List.range_succ, List.map_append, List.flatten_append, levelLayers]
  congr 1
  · congr 1
    refine List.map_congr_left fun a ha => ?_
    rw [List.filter_filter]
    refine List.filter_congr fun i _ => ?_
    have := List.mem_range.mp ha
    by_cases h1 : lev i = a <;> simp [h1, this]
  · simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    refine List.filter_congr fun i hi => ?_
    have := h i hi
    by_cases h1 : lev i = k
    · simp [h1]
    · have : lev i < k := by omega
      simp [h1, this]

end GateCalculus

theorem levelLayers_perm (h : ∀ i ∈ l, lev i < k) : (levelLayers lev k l).flatten.Perm l := by
  induction k generalizing l with
  | zero =>
    cases l with
    | nil => exact .refl _
    | cons i l => exact absurd (h i List.mem_cons_self) (Nat.not_lt_zero _)
  | succ k ih =>
    rw [levelLayers_succ h]
    refine (List.Perm.append_right _ (ih fun i hi => ?_)).trans (List.filter_append_perm _ l)
    simpa using (List.mem_filter.mp hi).2

/-- Sorting by levels does not change the product if positions in the wrong order commute. -/
theorem gprod_levelLayers {G : ι → Gate V q} (h : ∀ i ∈ l, lev i < k)
    (hc : l.Pairwise fun i j => lev j < lev i → Commute (G i).op (G j).op) :
    gprod ((levelLayers lev k l).flatten.map G) = gprod (l.map G) := by
  induction k generalizing l with
  | zero =>
    cases l with
    | nil => rfl
    | cons i l => exact absurd (h i List.mem_cons_self) (Nat.not_lt_zero _)
  | succ k ih =>
    rw [levelLayers_succ h, List.map_append, gprod_append,
      ih (fun i hi => by simpa using (List.mem_filter.mp hi).2) (hc.sublist List.filter_sublist)]
    refine (gprod_eq_filter_mul_filter _ G l (hc.imp_of_mem fun {i j} hi hj h1 h2 h3 => h1 ?_)).symm
    simp only [decide_eq_false_iff_not, decide_eq_true_eq] at h2 h3
    omega

/-- **Layers from levels**, for a list of positions. The layers depend on the declared supports
only, so they serve several lists of gates at once. -/
theorem exists_index_layers_of_level (S : ι → Finset V) (lev : ι → ℕ) (hk : ∀ i ∈ l, lev i < k)
    (h : l.Pairwise fun i j => ¬ Disjoint (S i) (S j) → lev i < lev j) :
    ∃ ls : List (List ι), ls.length = k ∧
      (∀ m ∈ ls, (m.Pairwise fun i j => Disjoint (S i) (S j)) ∧ m.Sublist l) ∧
      ls.flatten.Perm l ∧ ∀ {q : ℕ} (G : ι → Gate V q), (∀ i ∈ l, (G i).supp ⊆ S i) →
        gprod (ls.flatten.map G) = gprod (l.map G) ∧
        ginv (ls.flatten.map G) = ginv (l.map G) := by
  refine ⟨levelLayers lev k l, length_levelLayers _ _ _, fun m hm => ?_, levelLayers_perm hk,
    fun G hG => ?_⟩
  · obtain ⟨h1, a, ha⟩ := mem_levelLayers hm
    refine ⟨(h.sublist h1).imp_of_mem fun hi hj hij => by_contra fun hd => ?_, h1⟩
    exact (hij hd).ne ((ha _ hi).trans (ha _ hj).symm)
  · have h1 : gprod ((levelLayers lev k l).flatten.map G) = gprod (l.map G) :=
      gprod_levelLayers hk <| h.imp_of_mem fun hi hj hij hlt => Gate.commute <|
        disjoint_of_subset_left (hG _ hi) <| disjoint_of_subset_right (hG _ hj) <|
          by_contra fun hd => (hij hd).asymm hlt
    exact ⟨h1, ginv_congr h1⟩

/-! #### Layers from a bound on chains -/

/-- Every position of a list can be given the length of a longest chain that starts there. -/
theorem GateCalculus.exists_heights (R : ι → ι → Prop) (l : List ι) :
    ∃ t : List (ℕ × ι), t.map Prod.snd = l ∧ (t.Pairwise fun a b => R a.2 b.2 → b.1 < a.1) ∧
      ∀ a ∈ t, ∃ c : List ι, (a.2 :: c).Sublist l ∧ (a.2 :: c).IsChain R ∧ c.length = a.1 := by
  classical
  induction l with
  | nil => exact ⟨[], rfl, .nil, by simp⟩
  | cons i l ih =>
    obtain ⟨t, h1, h2, h3⟩ := ih
    -- the height is one more than the largest height of a later related position
    obtain ⟨n, hn, hmax⟩ : ∃ n : ℕ, (n = 0 ∨ ∃ b ∈ t, R i b.2 ∧ n = b.1 + 1) ∧
        ∀ b ∈ t, R i b.2 → b.1 < n := by
      clear h1 h2 h3
      induction t with
      | nil => exact ⟨0, Or.inl rfl, by simp⟩
      | cons b t ih =>
        obtain ⟨n, hn, hmax⟩ := ih
        by_cases hb : R i b.2 ∧ n ≤ b.1
        · refine ⟨b.1 + 1, Or.inr ⟨b, List.mem_cons_self, hb.1, rfl⟩, fun a ha hR => ?_⟩
          rcases List.mem_cons.mp ha with rfl | ha
          · exact Nat.lt_succ_self _
          · exact (hmax a ha hR).trans_le (hb.2.trans (Nat.le_succ _))
        · refine ⟨n, hn.imp_right fun ⟨a, ha, h⟩ => ⟨a, List.mem_cons_of_mem b ha, h⟩,
            fun a ha hR => ?_⟩
          rcases List.mem_cons.mp ha with rfl | ha
          · exact lt_of_not_ge fun h => hb ⟨hR, h⟩
          · exact hmax a ha hR
    refine ⟨(n, i) :: t, by simp [h1], List.pairwise_cons.mpr ⟨hmax, h2⟩, fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · rcases hn with rfl | ⟨b, hb, hR, rfl⟩
      · exact ⟨[], (List.nil_sublist l).cons₂ i, .singleton _, rfl⟩
      · obtain ⟨c, hc1, hc2, hc3⟩ := h3 b hb
        exact ⟨b.2 :: c, hc1.cons₂ i, .cons_cons hR hc2, by simp [hc3]⟩
    · obtain ⟨c, hc1, hc2, hc3⟩ := h3 a ha
      exact ⟨c, hc1.cons i, hc2, hc3⟩

/-- **Layers from a bound on chains**, for a list of positions. If a chain of positions with
consecutive supports intersecting has at most `k` members, the list can be sorted into `k` layers
with disjoint supports. -/
theorem exists_index_layers (S : ι → Finset V) (h : ∀ c : List ι, c.Sublist l →
    c.IsChain (fun i j => ¬ Disjoint (S i) (S j)) → c.length ≤ k) :
    ∃ ls : List (List ι), ls.length = k ∧
      (∀ m ∈ ls, (m.Pairwise fun i j => Disjoint (S i) (S j)) ∧ m.Sublist l) ∧
      ls.flatten.Perm l ∧ ∀ {q : ℕ} (G : ι → Gate V q), (∀ i ∈ l, (G i).supp ⊆ S i) →
        gprod (ls.flatten.map G) = gprod (l.map G) ∧
        ginv (ls.flatten.map G) = ginv (l.map G) := by
  obtain ⟨t, h1, h2, h3⟩ := GateCalculus.exists_heights (fun i j => ¬ Disjoint (S i) (S j)) l
  have hlt : ∀ a ∈ t, a.1 < k := fun a ha => by
    obtain ⟨c, hc1, hc2, hc3⟩ := h3 a ha
    have := h _ hc1 hc2
    rw [List.length_cons] at this
    omega
  obtain ⟨ls, h4, h5, h6, h7⟩ := exists_index_layers_of_level (l := t) (k := k)
    (fun a => S a.2) (fun a => k - 1 - a.1)
    (fun a ha => by have := hlt a ha; change k - 1 - a.1 < k; omega)
    (h2.imp_of_mem fun {a b} ha hb hab hd => by
      have := hab hd
      have := hlt a ha
      change k - 1 - a.1 < k - 1 - b.1
      omega)
  refine ⟨ls.map (List.map Prod.snd), by simpa using h4, fun m hm => ?_, ?_, fun G hG => ?_⟩
  · obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm
    exact ⟨List.pairwise_map.mpr (h5 m' hm').1, h1 ▸ (h5 m' hm').2.map Prod.snd⟩
  · rw [← List.map_flatten, ← h1]; exact h6.map Prod.snd
  · have h8 := h7 (fun a => G a.2) fun a ha =>
      hG a.2 (h1 ▸ List.mem_map_of_mem (f := Prod.snd) ha)
    rw [← List.map_flatten, List.map_map, ← h1, List.map_map]
    exact h8

/-! #### Layers of a list of gates -/

variable {gs : List (Gate V q)}

/-- **Layers from levels.** The level increases along intersecting supports. -/
theorem exists_layers_of_level (lev : Fin gs.length → Fin k)
    (h : ∀ i j, i < j → ¬ Disjoint (gs.get i).supp (gs.get j).supp → lev i < lev j) :
    ∃ ls : List (List (Gate V q)), ls.length = k ∧ (∀ m ∈ ls, DisjointLayer m ∧ m.Sublist gs) ∧
      ls.flatten.Perm gs ∧ gprod ls.flatten = gprod gs ∧ ginv ls.flatten = ginv gs := by
  obtain ⟨ls, h1, h2, h3, h4⟩ := exists_index_layers_of_level (l := List.finRange gs.length)
    (k := k) (fun i => (gs.get i).supp) (fun i => lev i) (fun i _ => (lev i).2)
    ((List.pairwise_lt_finRange _).imp fun hij hd => h _ _ hij hd)
  have h5 := h4 gs.get fun i _ => Subset.rfl
  have e : (List.finRange gs.length).map gs.get = gs := List.map_get_finRange gs
  rw [e] at h5
  refine ⟨ls.map (List.map gs.get), by simpa using h1, fun m hm => ?_, ?_, ?_⟩
  · obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm
    have h6 := (h2 m' hm').2.map gs.get
    rw [e] at h6
    exact ⟨List.pairwise_map.mpr (h2 m' hm').1, h6⟩
  · have h6 := h3.map gs.get
    rwa [e, List.map_flatten] at h6
  · rwa [← List.map_flatten]

/-- **Layers from a bound on chains.** If a chain of gates, in the order of the list and with
consecutive supports intersecting, has at most `k` members, then the list can be sorted into `k`
disjoint layers without changing the product. -/
theorem exists_layers (h : ∀ c : List (Gate V q), c.Sublist gs →
    c.IsChain (fun g h => ¬ Disjoint g.supp h.supp) → c.length ≤ k) :
    ∃ ls : List (List (Gate V q)), ls.length = k ∧ (∀ m ∈ ls, DisjointLayer m ∧ m.Sublist gs) ∧
      ls.flatten.Perm gs ∧ gprod ls.flatten = gprod gs ∧ ginv ls.flatten = ginv gs := by
  obtain ⟨ls, h1, h2, h3, h4⟩ := exists_index_layers Gate.supp h
  have h5 := h4 id fun _ _ => Subset.rfl
  simp only [List.map_id] at h5
  exact ⟨ls, h1, h2, h3, h5⟩

/-- The same with a chain of `k + 1` positions `f 0 < f 1 < … < f k`. -/
theorem exists_layers_of_no_chain (h : ¬ ∃ f : Fin (k + 1) → Fin gs.length, StrictMono f ∧
    ∀ i : Fin k, ¬ Disjoint (gs.get (f i.castSucc)).supp (gs.get (f i.succ)).supp) :
    ∃ ls : List (List (Gate V q)), ls.length = k ∧ (∀ m ∈ ls, DisjointLayer m ∧ m.Sublist gs) ∧
      ls.flatten.Perm gs ∧ gprod ls.flatten = gprod gs ∧ ginv ls.flatten = ginv gs := by
  refine exists_layers fun c hc hch => not_lt.mp fun hlt => h ?_
  obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hc
  refine ⟨fun i => f (i.castLE hlt), fun i j hij => f.strictMono hij, fun i => ?_⟩
  rw [← hf, ← hf]
  exact List.isChain_iff_getElem.mp hch i (by omega)

end Layering

section LayeredTorus
variable {L k r : ℕ} [NeZero L] {η : ℝ} {gs : List (Gate (Site L) q)}
  {ls : List (List (Gate (Site L) q))}

/-- Layers of gates with small supports are layered. -/
theorem Layered.of_layers (hk : ls.length ≤ k) (h : ∀ m ∈ ls, DisjointLayer m ∧ m.Sublist gs)
    (hr : ∀ g ∈ gs, DiamLE g.supp r) : Layered k r ls :=
  ⟨hk, fun m hm => ⟨(h m hm).1, fun g hg => hr g ((h m hm).2.subset hg)⟩⟩

/-- A list of gates with small supports and short chains is a layered list. -/
theorem exists_layered (h : ∀ c : List (Gate (Site L) q), c.Sublist gs →
    c.IsChain (fun g h => ¬ Disjoint g.supp h.supp) → c.length ≤ k)
    (hr : ∀ g ∈ gs, DiamLE g.supp r) :
    ∃ ls : List (List (Gate (Site L) q)), Layered k r ls ∧ ls.flatten.Perm gs ∧
      gprod ls.flatten = gprod gs ∧ ginv ls.flatten = ginv gs := by
  obtain ⟨ls, h1, h2, h3, h4⟩ := exists_layers h
  exact ⟨ls, .of_layers h1.le h2 hr, h3, h4⟩

theorem IsBranch.of_layers (hk : ls.length ≤ k) (h : ∀ m ∈ ls, DisjointLayer m ∧ m.Sublist gs)
    (hr : ∀ g ∈ gs, DiamLE g.supp r) (hη : ∀ g ∈ gs, g.IsUnitary ∨ g.size ≤ η) :
    IsBranch k r η ls := by
  refine ⟨.of_layers hk h hr, fun g hg => ?_⟩
  obtain ⟨m, hm, hgm⟩ := List.mem_flatten.mp hg
  exact hη g ((h m hm).2.subset hgm)

end LayeredTorus

/-! #### Greedy coloring -/

section Coloring
variable {α : Type*} [DecidableEq α]

/-- **Greedy coloring** of a finite set: if every element of `s` has at most `D` related elements
in `s` other than itself, `D + 1` colors suffice. -/
theorem exists_coloring_finset (R : α → α → Prop) [DecidableRel R] (s : Finset α)
    (hR : ∀ a ∈ s, ∀ b ∈ s, R a b → R b a) {D : ℕ}
    (hD : ∀ a ∈ s, #{b ∈ s | b ≠ a ∧ R a b} ≤ D) :
    ∃ c : α → Fin (D + 1), ∀ a ∈ s, ∀ b ∈ s, a ≠ b → R a b → c a ≠ c b := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | insert x s hx ih =>
    obtain ⟨c, hc⟩ := ih (fun a ha b hb => hR a (mem_insert_of_mem ha) b (mem_insert_of_mem hb))
      fun a ha => (card_le_card (filter_subset_filter _ (subset_insert x s))).trans
        (hD a (mem_insert_of_mem ha))
    -- a color that no related element of `s` has
    obtain ⟨y, _, hy⟩ := exists_mem_notMem_of_card_lt_card (s := ({b ∈ s | R x b}).image c)
      (t := univ) (by
        rw [card_univ, Fintype.card_fin]
        refine Nat.lt_succ_of_le (card_image_le.trans (le_trans (card_le_card fun b hb => ?_)
          (hD x (mem_insert_self x s))))
        rw [mem_filter] at hb ⊢
        exact ⟨mem_insert_of_mem hb.1, fun h => hx (h ▸ hb.1), hb.2⟩)
    have hy' : ∀ b ∈ s, R x b → c b ≠ y := fun b hb hxb h =>
      hy (mem_image.mpr ⟨b, mem_filter.mpr ⟨hb, hxb⟩, h⟩)
    refine ⟨Function.update c x y, fun a ha b hb hab hRab => ?_⟩
    rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
    · exact absurd rfl hab
    · rw [Function.update_self, Function.update_of_ne hab.symm]
      exact (hy' b hb' hRab).symm
    · rw [Function.update_self, Function.update_of_ne hab]
      exact hy' a ha' (hR a ha b hb hRab)
    · have h1 : a ≠ x := fun h => hx (h ▸ ha')
      have h2 : b ≠ x := fun h => hx (h ▸ hb')
      rw [Function.update_of_ne h1, Function.update_of_ne h2]
      exact hc a ha' b hb' hab hRab

/-- **Greedy coloring.** A symmetric relation on a finite type in which every element is related to
at most `D` others has a coloring with `D + 1` colors. -/
theorem exists_coloring [Fintype α] (R : α → α → Prop) [DecidableRel R]
    (hR : ∀ a b, R a b → R b a) {D : ℕ} (hD : ∀ a, #{b | b ≠ a ∧ R a b} ≤ D) :
    ∃ c : α → Fin (D + 1), ∀ a b, a ≠ b → R a b → c a ≠ c b := by
  obtain ⟨c, hc⟩ := exists_coloring_finset R univ (fun a _ b _ => hR a b) fun a _ => hD a
  exact ⟨c, fun a b => hc a (mem_univ a) b (mem_univ b)⟩

omit [Fintype V] in
/-- If every site lies in at most `b` of the sets and `Z` has at most `n` sites, then `Z` meets at
most `n b` of the sets. -/
theorem card_not_disjoint_le {S : α → Finset V} {s : Finset α} {Z : Finset V} {n b : ℕ}
    (hZ : #Z ≤ n) (hb : ∀ x ∈ Z, #{j ∈ s | x ∈ S j} ≤ b) :
    #{j ∈ s | ¬ Disjoint Z (S j)} ≤ n * b := by
  have h : ({j ∈ s | ¬ Disjoint Z (S j)} : Finset α) ⊆ Z.biUnion fun x => {j ∈ s | x ∈ S j} := by
    intro j hj
    obtain ⟨h1, h2⟩ := mem_filter.mp hj
    obtain ⟨x, hx, hxj⟩ := Finset.not_disjoint_iff.mp h2
    exact mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨h1, hxj⟩⟩
  exact (card_le_card h).trans ((card_biUnion_le_card_mul _ _ _ hb).trans
    (Nat.mul_le_mul_right b hZ))

end Coloring

/-! #### Layers of commuting gates -/

section CommutingLayers
variable {l : List ι} {D : ℕ}

/-- **Layers of commuting gates**, for a list of distinct positions. If each support meets at most
`D` others, the list can be sorted into `D + 1` layers with disjoint supports. The product of any
commuting gates at these positions is unchanged. -/
theorem exists_index_layers_of_commute [DecidableEq ι] (S : ι → Finset V) (hl : l.Nodup)
    (hD : ∀ i ∈ l, #{j ∈ l.toFinset | j ≠ i ∧ ¬ Disjoint (S i) (S j)} ≤ D) :
    ∃ ls : List (List ι), ls.length = D + 1 ∧
      (∀ m ∈ ls, (m.Pairwise fun i j => Disjoint (S i) (S j)) ∧ m.Sublist l) ∧
      ls.flatten.Perm l ∧ ∀ {q : ℕ} (G : ι → Gate V q),
        (l.Pairwise fun i j => Commute (G i).op (G j).op) →
        gprod (ls.flatten.map G) = gprod (l.map G) ∧
        ginv (ls.flatten.map G) = ginv (l.map G) := by
  obtain ⟨c, hc⟩ := exists_coloring_finset (fun i j => ¬ Disjoint (S i) (S j)) l.toFinset
    (fun i _ j _ h h' => h h'.symm) fun i hi => hD i (List.mem_toFinset.mp hi)
  have hk : ∀ i ∈ l, (c i : ℕ) < D + 1 := fun i _ => (c i).2
  refine ⟨levelLayers (fun i => c i) (D + 1) l, length_levelLayers _ _ _, fun m hm => ?_,
    levelLayers_perm hk, fun G hG => ?_⟩
  · obtain ⟨h1, a, ha⟩ := mem_levelLayers hm
    refine ⟨(List.Pairwise.sublist h1 hl).imp_of_mem fun {i j} hi hj hij =>
      by_contra fun hd => ?_, h1⟩
    exact hc i (List.mem_toFinset.mpr (h1.subset hi)) j (List.mem_toFinset.mpr (h1.subset hj)) hij
      hd (Fin.ext ((ha i hi).trans (ha j hj).symm))
  · have h1 := gprod_levelLayers (G := G) hk
      (hG.imp fun {i j} h (_ : (c j : ℕ) < c i) => h)
    exact ⟨h1, ginv_congr h1⟩

/-- **Layers of commuting gates.** If the gates of a list commute and each support meets the
supports at no more than `D` other positions, the list can be sorted into `D + 1` disjoint
layers. -/
theorem exists_layers_of_commute {gs : List (Gate V q)}
    (hc : gs.Pairwise fun g h => Commute g.op h.op)
    (hD : ∀ i : Fin gs.length,
      #{j : Fin gs.length | j ≠ i ∧ ¬ Disjoint (gs.get i).supp (gs.get j).supp} ≤ D) :
    ∃ ls : List (List (Gate V q)), ls.length = D + 1 ∧
      (∀ m ∈ ls, DisjointLayer m ∧ m.Sublist gs) ∧
      ls.flatten.Perm gs ∧ gprod ls.flatten = gprod gs ∧ ginv ls.flatten = ginv gs := by
  obtain ⟨ls, h1, h2, h3, h4⟩ := exists_index_layers_of_commute
    (l := List.finRange gs.length) (D := D) (fun i => (gs.get i).supp) (List.nodup_finRange _)
    fun i _ => by simpa using hD i
  have e : (List.finRange gs.length).map gs.get = gs := List.map_get_finRange gs
  have h5 := h4 gs.get (List.pairwise_map (R := fun g h : Gate V q => Commute g.op h.op).mp
    (by rwa [e]))
  rw [e] at h5
  refine ⟨ls.map (List.map gs.get), by simpa using h1, fun m hm => ?_, ?_, ?_⟩
  · obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm
    have h6 := (h2 m' hm').2.map gs.get
    rw [e] at h6
    exact ⟨List.pairwise_map.mpr (h2 m' hm').1, h6⟩
  · have h6 := h3.map gs.get
    rwa [e, List.map_flatten] at h6
  · rwa [← List.map_flatten]

end CommutingLayers

/-- The same on the torus: at most `b` of the supports contain any one site, and their diameters are
at most `r`. -/
theorem exists_index_layers_of_incidence {L r b : ℕ} [NeZero L] [DecidableEq ι] {l : List ι}
    (S : ι → Finset (Site L)) (hl : l.Nodup) (hr : ∀ i ∈ l, DiamLE (S i) r)
    (hb : ∀ x, #{j ∈ l.toFinset | x ∈ S j} ≤ b) :
    ∃ ls : List (List ι), ls.length = (2 * r + 1) ^ 2 * b + 1 ∧
      (∀ m ∈ ls, (m.Pairwise fun i j => Disjoint (S i) (S j)) ∧ m.Sublist l) ∧
      ls.flatten.Perm l ∧ ∀ {q : ℕ} (G : ι → Gate (Site L) q),
        (l.Pairwise fun i j => Commute (G i).op (G j).op) →
        gprod (ls.flatten.map G) = gprod (l.map G) ∧
        ginv (ls.flatten.map G) = ginv (l.map G) :=
  exists_index_layers_of_commute S hl fun i hi =>
    (card_le_card (monotone_filter_right _ fun _ _ h => h.2)).trans
      (card_not_disjoint_le (EvoAux.card_le_of_diamLE (hr i hi)) fun x _ => hb x)

/-! ### 7. Layers of commuting gates with overlapping supports

Conjugating the gates of a disjoint layer by one list gives commuting gates whose supports may
overlap. If such a list is read by whole layers, cones still grow by one diameter per layer. -/

section LayerReach
variable {S : ι → Finset V} {D : ι → Prop} [DecidablePred D] {G G' : ι → Gate V q} {l : List ι}
  {ls : List (List ι)} {Z : Finset V} {A : Op V q}

omit [Fintype V] in
/-- Read whole layers from the first one. In each layer the marked positions are included, and the
positions whose support meets `Z` or a support included in an earlier layer. -/
def layerReached (S : ι → Finset V) (D : ι → Prop) [DecidablePred D] :
    List (List ι) → Finset V → List (List ι)
  | [], _ => []
  | l :: ls, Z => (l.filter fun i => D i ∨ ¬ Disjoint (S i) Z) ::
      layerReached S D ls (Z ∪ suppUnion S (l.filter fun i => D i ∨ ¬ Disjoint (S i) Z))

omit [Fintype V] in
theorem layerReached_forall₂_sublist (S : ι → Finset V) (D : ι → Prop) [DecidablePred D]
    (ls : List (List ι)) (Z : Finset V) :
    List.Forall₂ List.Sublist (layerReached S D ls Z) ls := by
  induction ls generalizing Z with
  | nil => exact .nil
  | cons l ls ih => exact .cons List.filter_sublist (ih _)

omit [Fintype V] in
theorem layerReached_flatten_sublist (S : ι → Finset V) (D : ι → Prop) [DecidablePred D]
    (ls : List (List ι)) (Z : Finset V) : (layerReached S D ls Z).flatten.Sublist ls.flatten := by
  induction ls generalizing Z with
  | nil => exact .refl _
  | cons l ls ih => exact List.filter_sublist.append (ih _)

omit [Fintype V] in
/-- For disjoint layers this is the cone of the flattened list. -/
theorem layerReached_flatten_eq (h : ∀ l ∈ ls, l.Pairwise fun i j => Disjoint (S i) (S j))
    (Z : Finset V) : (layerReached S D ls Z).flatten = reached S D ls.flatten Z := by
  induction ls generalizing Z with
  | nil => rfl
  | cons l ls ih =>
    rw [layerReached, List.flatten_cons, List.flatten_cons, reached_append,
      ih fun m hm => h m (List.mem_cons_of_mem l hm), reached_eq_filter (h l List.mem_cons_self)]

/-- In a layer of commuting gates only the gates that meet `Z` act on an operator on `Z`. -/
theorem conj_eq_filter_of_commute (hA : SupportedOn Z A) (hS : ∀ i ∈ l, (G i).supp ⊆ S i)
    (h : ∀ i ∈ l, ¬ D i → (G i).op = (G' i).op)
    (hc : l.Pairwise fun i j => Commute (G i).op (G j).op)
    (hc' : l.Pairwise fun i j => Commute (G' i).op (G' j).op) :
    ginv (l.map G) * A * gprod (l.map G') =
        ginv ((l.filter fun i => D i ∨ ¬ Disjoint (S i) Z).map G) * A *
          gprod ((l.filter fun i => D i ∨ ¬ Disjoint (S i) Z).map G') ∧
      gprod (l.map G') * A * ginv (l.map G) =
        gprod ((l.filter fun i => D i ∨ ¬ Disjoint (S i) Z).map G') * A *
          ginv ((l.filter fun i => D i ∨ ¬ Disjoint (S i) Z).map G) := by
  set p : ι → Bool := fun i => decide (D i ∨ ¬ Disjoint (S i) Z) with hp
  have h1 := gprod_eq_filter_mul_filter p G l (hc.imp fun h _ _ => h)
  have h1' := gprod_eq_filter_mul_filter p G' l (hc'.imp fun h _ _ => h)
  have hr : ∀ i ∈ l.filter fun i => !p i, i ∈ l ∧ ¬ D i ∧ Disjoint (S i) Z := fun i hi => by
    obtain ⟨h2, h3⟩ := List.mem_filter.mp hi
    exact ⟨h2, by simpa [hp] using h3⟩
  have h2 : gprod ((l.filter fun i => !p i).map G') = gprod ((l.filter fun i => !p i).map G) :=
    gprod_map_congr fun i hi => (h i (hr i hi).1 (hr i hi).2.1).symm
  have h3 : ∀ g ∈ (l.filter fun i => !p i).map G, Disjoint g.supp Z := fun g hg => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    exact disjoint_of_subset_left (hS i (hr i hi).1) (hr i hi).2.2
  -- the products of included and of omitted gates commute
  have hcomm : ∀ {H : ι → Gate V q}, (l.Pairwise fun i j => Commute (H i).op (H j).op) →
      Commute (gprod ((l.filter p).map H)) (gprod ((l.filter fun i => !p i).map H)) := by
    intro H hH
    have h4 := gprod_perm_of_commute (List.pairwise_map.mpr (hH.sublist (List.Sublist.refl l)))
      ((List.filter_append_perm p l).symm.map H)
    have h5 := gprod_perm_of_commute (List.pairwise_map.mpr (hH.sublist (List.Sublist.refl l)))
      (((List.filter_append_perm p l).symm.trans List.perm_append_comm).map H)
    rw [List.map_append, gprod_append] at h4 h5
    exact h4.symm.trans h5
  have h4 : ginv (l.map G) =
      ginv ((l.filter p).map G) * ginv ((l.filter fun i => !p i).map G) := by
    rw [← ginv_append]
    exact ginv_congr ((h1.trans (hcomm hc).eq).trans (gprod_append _ _).symm)
  have h4' : ginv (l.map G) =
      ginv ((l.filter fun i => !p i).map G) * ginv ((l.filter p).map G) := by
    rw [← ginv_append]
    exact ginv_congr (h1.trans (gprod_append _ _).symm)
  constructor
  · calc ginv (l.map G) * A * gprod (l.map G')
        = ginv ((l.filter p).map G) * (ginv ((l.filter fun i => !p i).map G) * A *
            gprod ((l.filter fun i => !p i).map G)) * gprod ((l.filter p).map G') := by
          rw [h4, h1', (hcomm hc').eq, h2]; simp only [mul_assoc]
      _ = _ := by rw [conj_eq_self_of_disjoint hA h3]
  · calc gprod (l.map G') * A * ginv (l.map G)
        = gprod ((l.filter p).map G') * (gprod ((l.filter fun i => !p i).map G) * A *
            ginv ((l.filter fun i => !p i).map G)) * ginv ((l.filter p).map G) := by
          rw [h4', h1', h2]; simp only [mul_assoc]
      _ = _ := by rw [conj_eq_self_of_disjoint' hA h3]

private theorem supportedOn_layer {l' : List ι} (hA : SupportedOn Z A)
    (hS : ∀ i ∈ l', (G i).supp ⊆ S i) (hS' : ∀ i ∈ l', (G' i).supp ⊆ S i) :
    SupportedOn (Z ∪ suppUnion S l') (ginv (l'.map G) * A * gprod (l'.map G')) ∧
      SupportedOn (Z ∪ suppUnion S l') (gprod (l'.map G') * A * ginv (l'.map G)) := by
  have h1 : ∀ g ∈ l'.map G, g.supp ⊆ Z ∪ suppUnion S l' := fun g hg => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    exact ((hS i hi).trans (subset_suppUnion hi)).trans subset_union_right
  have h2 : ∀ g ∈ l'.map G', g.supp ⊆ Z ∪ suppUnion S l' := fun g hg => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    exact ((hS' i hi).trans (subset_suppUnion hi)).trans subset_union_right
  have h3 := hA.mono (subset_union_left (s₂ := suppUnion S l'))
  exact ⟨((supportedOn_ginv h1).mul h3).mul (supportedOn_gprod h2),
    ((supportedOn_gprod h2).mul h3).mul (supportedOn_ginv h1)⟩

/-- **Cones in lists of commuting layers.** For layers of commuting gates, two lists that differ at
the marked positions only, and an operator on `Z`, only the positions in `layerReached` matter. With
`A = 1` and `Z = ∅` this is the ratio on the right. -/
theorem conj_eq_layerReached (hA : SupportedOn Z A) (hS : ∀ i ∈ ls.flatten, (G i).supp ⊆ S i)
    (hS' : ∀ i ∈ ls.flatten, (G' i).supp ⊆ S i)
    (h : ∀ i ∈ ls.flatten, ¬ D i → (G i).op = (G' i).op)
    (hc : ∀ l ∈ ls, l.Pairwise fun i j => Commute (G i).op (G j).op)
    (hc' : ∀ l ∈ ls, l.Pairwise fun i j => Commute (G' i).op (G' j).op) :
    ginv (ls.flatten.map G) * A * gprod (ls.flatten.map G') =
        ginv ((layerReached S D ls Z).flatten.map G) * A *
          gprod ((layerReached S D ls Z).flatten.map G') ∧
      SupportedOn (Z ∪ suppUnion S (layerReached S D ls Z).flatten)
        (ginv (ls.flatten.map G) * A * gprod (ls.flatten.map G')) := by
  induction ls generalizing Z A with
  | nil => exact ⟨rfl, by simpa [layerReached] using hA⟩
  | cons l ls ih =>
    simp only [List.flatten_cons, List.mem_append] at hS hS' h
    have h1 := (conj_eq_filter_of_commute (D := D) hA (fun i hi => hS i (Or.inl hi))
      (fun i hi => h i (Or.inl hi)) (hc l List.mem_cons_self) (hc' l List.mem_cons_self)).1
    have h2 := (supportedOn_layer (l' := l.filter fun i => D i ∨ ¬ Disjoint (S i) Z) hA
      (fun i hi => hS i (Or.inl (List.mem_filter.mp hi).1))
      fun i hi => hS' i (Or.inl (List.mem_filter.mp hi).1)).1
    obtain ⟨h3, h4⟩ := ih h2 (fun i hi => hS i (Or.inr hi)) (fun i hi => hS' i (Or.inr hi))
      (fun i hi => h i (Or.inr hi)) (fun m hm => hc m (List.mem_cons_of_mem l hm))
      fun m hm => hc' m (List.mem_cons_of_mem l hm)
    have e : ginv ((l :: ls).flatten.map G) * A * gprod ((l :: ls).flatten.map G') =
        ginv (ls.flatten.map G) *
          (ginv ((l.filter fun i => D i ∨ ¬ Disjoint (S i) Z).map G) * A *
            gprod ((l.filter fun i => D i ∨ ¬ Disjoint (S i) Z).map G')) *
          gprod (ls.flatten.map G') := by
      rw [← h1, List.flatten_cons, List.map_append, List.map_append, ginv_append, gprod_append]
      simp only [mul_assoc]
    rw [e, layerReached, List.flatten_cons, suppUnion_append, ← union_assoc]
    refine ⟨?_, h4⟩
    rw [h3, List.map_append, List.map_append, ginv_append, gprod_append]
    simp only [mul_assoc]

/-- The same for `(gprod l') A (gprod l)⁻¹`, where the layers are read from the last one. -/
theorem conj_eq_layerReached_reverse (hA : SupportedOn Z A)
    (hS : ∀ i ∈ ls.flatten, (G i).supp ⊆ S i) (hS' : ∀ i ∈ ls.flatten, (G' i).supp ⊆ S i)
    (h : ∀ i ∈ ls.flatten, ¬ D i → (G i).op = (G' i).op)
    (hc : ∀ l ∈ ls, l.Pairwise fun i j => Commute (G i).op (G j).op)
    (hc' : ∀ l ∈ ls, l.Pairwise fun i j => Commute (G' i).op (G' j).op) :
    gprod (ls.flatten.map G') * A * ginv (ls.flatten.map G) =
        gprod ((layerReached S D ls.reverse Z).reverse.flatten.map G') * A *
          ginv ((layerReached S D ls.reverse Z).reverse.flatten.map G) ∧
      SupportedOn (Z ∪ suppUnion S (layerReached S D ls.reverse Z).flatten)
        (gprod (ls.flatten.map G') * A * ginv (ls.flatten.map G)) := by
  induction ls using List.reverseRecOn generalizing Z A with
  | nil => exact ⟨rfl, by simpa [layerReached] using hA⟩
  | append_singleton ls l ih =>
    simp only [List.flatten_append, List.flatten_singleton, List.mem_append] at hS hS' h
    have hl : l ∈ ls ++ [l] := List.mem_append_right _ (List.mem_singleton_self l)
    have h1 := (conj_eq_filter_of_commute (D := D) hA (fun i hi => hS i (Or.inr hi))
      (fun i hi => h i (Or.inr hi)) (hc l hl) (hc' l hl)).2
    have h2 := (supportedOn_layer (l' := l.filter fun i => D i ∨ ¬ Disjoint (S i) Z) hA
      (fun i hi => hS i (Or.inr (List.mem_filter.mp hi).1))
      fun i hi => hS' i (Or.inr (List.mem_filter.mp hi).1)).2
    obtain ⟨h3, h4⟩ := ih h2 (fun i hi => hS i (Or.inl hi)) (fun i hi => hS' i (Or.inl hi))
      (fun i hi => h i (Or.inl hi)) (fun m hm => hc m (List.mem_append_left _ hm))
      fun m hm => hc' m (List.mem_append_left _ hm)
    have e : gprod ((ls ++ [l]).flatten.map G') * A * ginv ((ls ++ [l]).flatten.map G) =
        gprod (ls.flatten.map G') *
          (gprod ((l.filter fun i => D i ∨ ¬ Disjoint (S i) Z).map G') * A *
            ginv ((l.filter fun i => D i ∨ ¬ Disjoint (S i) Z).map G)) *
          ginv (ls.flatten.map G) := by
      rw [← h1, List.flatten_append, List.flatten_singleton, List.map_append, List.map_append,
        ginv_append, gprod_append]
      simp only [mul_assoc]
    rw [e, List.reverse_append, List.reverse_singleton, List.singleton_append, layerReached,
      List.flatten_cons, suppUnion_append, ← union_assoc]
    refine ⟨?_, h4⟩
    rw [h3, List.reverse_cons, List.flatten_append, List.flatten_singleton, List.map_append,
      List.map_append, ginv_append, gprod_append]
    simp only [mul_assoc]

/-- The cost of a conjugation by a list of commuting layers. -/
theorem norm_conj_layerReached_le {c : ι → ℝ} (hA : SupportedOn Z A)
    (hS : ∀ i ∈ ls.flatten, (G i).supp ⊆ S i)
    (hc : ∀ l ∈ ls, l.Pairwise fun i j => Commute (G i).op (G j).op)
    (hb : ∀ i ∈ (layerReached S (fun _ => False) ls Z).flatten, (G i).CostLE (c i)) :
    ‖ginv (ls.flatten.map G) * A * gprod (ls.flatten.map G)‖ ≤
      ‖A‖ * Real.exp (2 * ((layerReached S (fun _ => False) ls Z).flatten.map c).sum) := by
  rw [(conj_eq_layerReached (D := fun _ => False) hA hS hS (fun _ _ _ => rfl) hc hc).1, two_mul,
    Real.exp_add, ← mul_assoc, mul_comm ‖A‖]
  exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (norm_ginv_map_le_exp hb) (norm_nonneg _)))
    (norm_gprod_map_le_exp hb) (norm_nonneg _) (by positivity))

theorem norm_conj_layerReached_reverse_le {c : ι → ℝ} (hA : SupportedOn Z A)
    (hS : ∀ i ∈ ls.flatten, (G i).supp ⊆ S i)
    (hc : ∀ l ∈ ls, l.Pairwise fun i j => Commute (G i).op (G j).op)
    (hb : ∀ i ∈ (layerReached S (fun _ => False) ls.reverse Z).flatten, (G i).CostLE (c i)) :
    ‖gprod (ls.flatten.map G) * A * ginv (ls.flatten.map G)‖ ≤
      ‖A‖ * Real.exp (2 * ((layerReached S (fun _ => False) ls.reverse Z).flatten.map c).sum) := by
  have hp : (layerReached S (fun _ => False) ls.reverse Z).reverse.flatten.Perm
      (layerReached S (fun _ => False) ls.reverse Z).flatten :=
    (List.reverse_perm _).flatten
  have hb' := fun i hi => hb i (hp.mem_iff.mp hi)
  have h1 := norm_ginv_map_le_exp hb'
  have h2 := norm_gprod_map_le_exp hb'
  rw [(hp.map c).sum_eq] at h1 h2
  rw [(conj_eq_layerReached_reverse (D := fun _ => False) hA hS hS (fun _ _ _ => rfl) hc hc).1,
    two_mul, Real.exp_add, ← mul_assoc, mul_comm ‖A‖]
  exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))) h1 (norm_nonneg _) (by positivity))

omit [Fintype V] in
/-- If at most `b` of the sets contain any one site, at most `#Z b` of them meet `Z`. -/
theorem length_filter_not_disjoint_le {b : ℕ} (hb : ∀ x, (l.filter fun i => x ∈ S i).length ≤ b)
    (Z : Finset V) : (l.filter fun i => ¬ Disjoint (S i) Z).length ≤ #Z * b := by
  induction Z using Finset.induction_on with
  | empty => simp
  | insert x Z hx ih =>
    rw [card_insert_of_notMem hx, add_mul, one_mul, add_comm]
    refine le_trans ?_ (add_le_add (hb x) ih)
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter,
      ← List.countP_eq_length_filter]
    clear hb ih
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.countP_cons, List.countP_cons, List.countP_cons]
      by_cases h1 : x ∈ S i <;> by_cases h2 : Disjoint (S i) Z <;>
        simp [h1, h2, disjoint_insert_right] at ih ⊢ <;> omega

omit [Fintype V] in
/-- The number of included positions, if in every layer at most `b` supports contain any one
site. -/
theorem length_layerReached_flatten_le {b : ℕ}
    (hb : ∀ l ∈ ls, ∀ x, (l.filter fun i => x ∈ S i).length ≤ b) (Z : Finset V) :
    (layerReached S (fun _ => False) ls Z).flatten.length ≤
      ls.length * (#(Z ∪ suppUnion S (layerReached S (fun _ => False) ls Z).flatten) * b) := by
  induction ls generalizing Z with
  | nil => simp [layerReached]
  | cons l ls ih =>
    have h1 := ih (fun m hm => hb m (List.mem_cons_of_mem l hm))
      (Z ∪ suppUnion S (l.filter fun i => False ∨ ¬ Disjoint (S i) Z))
    have h2 : (l.filter fun i => False ∨ ¬ Disjoint (S i) Z).length ≤ #Z * b := by
      simpa using length_filter_not_disjoint_le (hb l List.mem_cons_self) Z
    rw [layerReached, List.flatten_cons, List.length_append, suppUnion_append, ← union_assoc,
      List.length_cons, add_mul, one_mul, add_comm]
    exact add_le_add h1 (h2.trans (Nat.mul_le_mul_right b (card_le_card
      (subset_union_left.trans subset_union_left))))

end LayerReach

section LayerReachTorus
variable {L : ℕ} [NeZero L] {S : ι → Finset (Site L)} {D : ι → Prop} [DecidablePred D]
  {Z W : Finset (Site L)} {l : List ι} {ls : List (List ι)} {ds : List ℕ} {R k r : ℕ} {η : ℝ}

/-- **The radius for commuting layers** is again the sum of the diameters. The supports in a layer
may overlap. -/
theorem layerReached_subset_nbhd (h : List.Forall₂ (fun l d => ∀ i ∈ l, DiamLE (S i) d) ls ds)
    (hW : ∀ i ∈ ls.flatten, D i → S i ⊆ W) :
    Z ∪ suppUnion S (layerReached S D ls Z).flatten ⊆ nbhd (Z ∪ W) ds.sum := by
  induction h generalizing Z with
  | nil => simp [layerReached]
  | @cons l d ls ds h1 _ ih =>
    rw [List.flatten_cons] at hW
    have ih := ih (Z := Z ∪ suppUnion S (l.filter fun i => D i ∨ ¬ Disjoint (S i) Z))
      fun i hi => hW i (List.mem_append_right l hi)
    rw [layerReached, List.flatten_cons, suppUnion_append, ← union_assoc, List.sum_cons,
      ← nbhd_nbhd]
    refine ih.trans (nbhd_mono ?_ le_rfl)
    have h2 : W ⊆ nbhd (Z ∪ W) d := subset_union_right.trans (subset_nbhd _ d)
    refine union_subset (union_subset (subset_union_left.trans (subset_nbhd _ d)) ?_) h2
    refine suppUnion_subset_iff.mpr fun i hi => ?_
    have hil := (List.mem_filter.mp hi).1
    rcases (by simpa using (List.mem_filter.mp hi).2 : D i ∨ ¬ Disjoint (S i) Z) with h3 | h3
    · exact (hW i (List.mem_append_left _ hil) h3).trans h2
    · exact (h1 i hil).subset_nbhd fun h4 => h3 (disjoint_of_subset_right subset_union_left h4)

theorem layerReached_reverse_subset_nbhd
    (h : List.Forall₂ (fun l d => ∀ i ∈ l, DiamLE (S i) d) ls ds)
    (hW : ∀ i ∈ ls.flatten, D i → S i ⊆ W) :
    Z ∪ suppUnion S (layerReached S D ls.reverse Z).flatten ⊆ nbhd (Z ∪ W) ds.sum := by
  rw [← List.sum_reverse]
  exact layerReached_subset_nbhd (List.rel_reverse h) fun i hi =>
    hW i ((List.reverse_perm ls).flatten.mem_iff.mp hi)

/-- Neighborhoods of disjoint supports overlap a bounded number of times. -/
theorem length_filter_mem_nbhd_le (h : l.Pairwise fun i j => Disjoint (S i) (S j)) (r : ℕ)
    (x : Site L) : (l.filter fun i => x ∈ nbhd (S i) r).length ≤ (2 * r + 1) ^ 2 := by
  refine (length_le_card_of_pairwise_disjoint (S := S) (Z := nbhd {x} r)
    (h.sublist List.filter_sublist) fun i hi hd => ?_).trans (card_nbhd_singleton_le x r)
  have h1 : x ∈ nbhd (S i) r := by simpa using (List.mem_filter.mp hi).2
  exact Finset.disjoint_left.mp (disjoint_nbhd_comm.mpr hd) h1 (mem_singleton_self x)

/-- **Collecting the marked gates of a layered list on the left, layer by layer.** The marked gates
of layer `k` are moved through the unmarked gates of the layers before it. -/
theorem gprod_eq_marked_layers_mul (D : ι → Prop) [DecidablePred D] {G : ι → Gate (Site L) q}
    (h : ∀ l ∈ ls, l.Pairwise fun i j => Disjoint (S i) (S j))
    (hG : ∀ i ∈ ls.flatten, (G i).supp ⊆ S i) :
    gprod (ls.flatten.map G) =
      gprod (ls.mapIdx fun k l => (l.filter fun i => D i).map fun i =>
        Gate.push (((ls.take k).flatten.filter fun i => ¬ D i).map G) (G i)).flatten *
        gprod ((ls.flatten.filter fun i => ¬ D i).map G) := by
  have h1 : ∀ i ∈ ls.flatten, (idleAt D G i).supp ⊆ S i := fun i hi => by
    unfold idleAt
    split_ifs
    exacts [empty_subset _, hG i hi]
  rw [gprod_eq_marked_mul_unmarked D G, moveLeft_flatten h h1 fun i hi _ => hG i hi]
  simp only [Gate.push_map_idleAt]

/-- The mirror image: the marked gates of layer `k` are moved to the right, through the unmarked
gates of the layers after it. -/
theorem gprod_eq_mul_marked_layers (D : ι → Prop) [DecidablePred D] {G : ι → Gate (Site L) q}
    (h : ∀ l ∈ ls, l.Pairwise fun i j => Disjoint (S i) (S j))
    (hG : ∀ i ∈ ls.flatten, (G i).supp ⊆ S i) :
    gprod (ls.flatten.map G) = gprod ((ls.flatten.filter fun i => ¬ D i).map G) *
      gprod (ls.mapIdx fun k l => (l.filter fun i => D i).map fun i =>
        Gate.conj (((ls.drop (k + 1)).flatten.filter fun i => ¬ D i).map G) (G i)).flatten := by
  have h1 : ∀ i ∈ ls.flatten, (idleAt D G i).supp ⊆ S i := fun i hi => by
    unfold idleAt
    split_ifs
    exacts [empty_subset _, hG i hi]
  rw [gprod_eq_unmarked_mul_marked D G, moveRight_flatten h h1 fun i hi _ => hG i hi]
  simp only [Gate.conj_map_idleAt]

/-- **Separating the unitary frame of a branch product.** The weak changes of a branch product can
be moved to the left of its unitary gates. They keep their sizes and stay in commuting layers. Their
supports grow by at most `k r` and have bounded overlap. -/
theorem IsBranch.exists_weak_mul_unitary {ls : List (List (Gate (Site L) q))}
    (h : IsBranch k r η ls) :
    ∃ ws us : List (List (Gate (Site L) q)),
      gprod ls.flatten = gprod ws.flatten * gprod us.flatten ∧
      Layered k r us ∧ (∀ g ∈ us.flatten, g.IsUnitary) ∧ ws.length = ls.length ∧
      ∀ w ∈ ws, (w.Pairwise fun g h => Commute g.op h.op) ∧
        (∀ g ∈ w, g.size ≤ η ∧ DiamLE g.supp (r + 2 * (k * r))) ∧
        ∀ x, (w.filter fun g => x ∈ g.supp).length ≤ (2 * (k * r) + 1) ^ 2 := by
  classical
  have h1 := gprod_eq_marked_layers_mul (S := Gate.supp) (fun g : Gate (Site L) q => ¬ g.IsUnitary)
    (G := id) (fun l hl => (h.1.2 l hl).1) fun _ _ => Subset.rfl
  simp only [List.map_id, not_not] at h1
  rw [← flatten_map_filter] at h1
  refine ⟨_, _, h1, h.1.filter _, fun g hg => ?_, by simp, fun w hw => ?_⟩
  · rw [flatten_map_filter] at hg
    simpa using (List.mem_filter.mp hg).2
  · obtain ⟨n, hn, rfl⟩ := List.mem_mapIdx.mp hw
    set U := (ls.take n).flatten.filter fun g => decide g.IsUnitary with hU
    have hl := h.1.2 ls[n] (List.getElem_mem hn)
    have hUu : ∀ g ∈ U, g.IsUnitary := fun g hg => by simpa using (List.mem_filter.mp hg).2
    have hUs : U.Sublist ls.flatten :=
      List.filter_sublist.trans ((List.take_sublist n ls).flatten)
    have hsupp : ∀ g : Gate (Site L) q, (Gate.push U g).supp ⊆ nbhd g.supp (k * r) := fun g =>
      (cone_sublist hUs.reverse).trans (h.1.cone_reverse_subset_nbhd g.supp)
    refine ⟨List.pairwise_map.mpr ((hl.1.filter _).imp fun hd => Gate.commute_push
      (Gate.commute hd) U), fun g hg => ?_, fun x => ?_⟩
    · obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
      obtain ⟨hg1, hg2⟩ := List.mem_filter.mp hg'
      refine ⟨?_, GateCalculus.diamLE_mono ((hl.2 g' hg1).nbhd (k * r)) (hsupp g') le_rfl⟩
      rw [id, Gate.size_push_of_isUnitary hUu]
      exact (h.2 g' (List.mem_flatten.mpr ⟨_, List.getElem_mem hn, hg1⟩)).resolve_left
        (by simpa using hg2)
    · refine le_trans ?_ (length_filter_mem_nbhd_le (S := Gate.supp) (hl.1.filter
        fun g => ¬ g.IsUnitary) (k * r) x)
      rw [List.filter_map, List.length_map]
      exact (List.monotone_filter_right _ fun g hg => by
        simp only [Function.comp_apply, decide_eq_true_eq] at hg ⊢
        exact hsupp g hg).length_le

end LayerReachTorus

end GibbsDepth
