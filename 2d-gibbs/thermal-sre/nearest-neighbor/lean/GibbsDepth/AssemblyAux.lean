import GibbsDepth.Insertion
import GibbsDepth.Resolved

/-!
# Tools for the abstract assembly (Section 11.4)

* `cprod s f` is the product of a commuting family over a finite set. All families in the assembly have
  disjoint supports.
* `Parts D X`, `PosParts D W X`: the operator `X` is a product of operators, or of positive operators, on the
  disjoint sets `D c`. This is how a source splits over the components of the mesh.
* `Prepared k r η F R a X`: the operator `X` is a positive combination of branch products with at most `k`
  layers that do not touch the free sites `F`. The rules `Prepared.sum`, `Prepared.layer`,
  `Prepared.mul_blank`, `Prepared.of_posParts` and `Prepared.branchSum` follow the table in Section 11.4.
* The mesh: junctions and squares `Vtx n`, edges `Edg n`, the squares `around v` a junction, and the two
  squares `side1 e`, `side2 e` at an edge. `exists_labels` bounds the components after the two regroupings,
  and `Clustered.exists_notMem` finds a good junction near every junction.
-/

noncomputable section
open Matrix Finset CkgGap
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace GibbsDepth
namespace Assembly

/-! ### Products of commuting families -/

section Products
variable {I M : Type*}

/-- The product of a finite family in some fixed order. It is used for commuting families, for which the
order does not matter. -/
def cprod [Monoid M] (s : Finset I) (f : I → M) : M := (s.toList.map f).prod

section Monoid
variable [Monoid M] {s t : Finset I} {f g : I → M} {a : M}

theorem cprod_congr (h : ∀ i ∈ s, f i = g i) : cprod s f = cprod s g :=
  congrArg List.prod (List.map_congr_left fun i hi => h i (mem_toList.mp hi))

@[simp] theorem cprod_empty (f : I → M) : cprod ∅ f = 1 := by simp [cprod]

/-- For a commuting family any enumeration of the index set gives the same product. -/
theorem cprod_eq_prod {L : List I} (hL : L.Nodup) (hs : ∀ i, i ∈ L ↔ i ∈ s)
    (hc : ∀ i j, i ≠ j → Commute (f i) (f j)) : cprod s f = (L.map f).prod := by
  have hp : s.toList.Perm L :=
    (List.perm_ext_iff_of_nodup s.nodup_toList hL).mpr fun i => by rw [mem_toList, hs]
  refine (hp.map f).prod_eq' ?_
  rw [List.pairwise_map]
  exact s.nodup_toList.pairwise_of_forall_ne fun i _ j _ hij => hc i j hij

theorem cprod_insert [DecidableEq I] {i : I} (hi : i ∉ s) (hc : ∀ i j, i ≠ j → Commute (f i) (f j)) :
    cprod (insert i s) f = f i * cprod s f := by
  rw [cprod_eq_prod (L := i :: s.toList) (List.nodup_cons.mpr ⟨by rwa [mem_toList], s.nodup_toList⟩)
    (fun j => by simp) hc, List.map_cons, List.prod_cons]
  rfl

@[simp] theorem cprod_singleton (i : I) (f : I → M) : cprod {i} f = f i := by simp [cprod]

theorem cprod_union [DecidableEq I] (hst : Disjoint s t) (hc : ∀ i j, i ≠ j → Commute (f i) (f j)) :
    cprod (s ∪ t) f = cprod s f * cprod t f := by
  rw [cprod_eq_prod (L := s.toList ++ t.toList) (List.nodup_append.mpr ⟨s.nodup_toList, t.nodup_toList,
      fun i hi j hj hij => disjoint_left.mp hst (mem_toList.mp hi) (hij ▸ mem_toList.mp hj)⟩)
    (fun j => by simp) hc, List.map_append, List.prod_append]
  rfl

theorem cprod_univ_eq [Fintype I] [DecidableEq I] (s : Finset I)
    (hc : ∀ i j, i ≠ j → Commute (f i) (f j)) : cprod univ f = cprod sᶜ f * cprod s f := by
  rw [← cprod_union disjoint_compl_left hc, union_comm, union_compl]

theorem commute_cprod (h : ∀ i ∈ s, Commute a (f i)) : Commute a (cprod s f) :=
  Commute.list_prod_right _ _ fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact h i (mem_toList.mp hi)

theorem commute_cprod_cprod (h : ∀ i ∈ s, ∀ j ∈ t, Commute (f i) (g j)) :
    Commute (cprod s f) (cprod t g) :=
  commute_cprod fun j hj => (commute_cprod fun i hi => (h i hi j hj).symm).symm

/-- The product of the products. -/
theorem cprod_mul [DecidableEq I] (hf : ∀ i j, i ≠ j → Commute (f i) (f j))
    (hg : ∀ i j, i ≠ j → Commute (g i) (g j)) (hfg : ∀ i j, i ≠ j → Commute (f i) (g j)) :
    cprod s (fun i => f i * g i) = cprod s f * cprod s g := by
  have hh : ∀ i j, i ≠ j → Commute (f i * g i) (f j * g j) := fun i j hij =>
    ((hf i j hij).mul_right (hfg i j hij)).mul_left (((hfg j i hij.symm).symm).mul_right (hg i j hij))
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 : Commute (g i) (cprod s f) := commute_cprod fun j hj =>
      (hfg j i fun e => hi (e ▸ hj)).symm
    rw [cprod_insert hi hh, cprod_insert hi hf, cprod_insert hi hg, ih]
    calc f i * g i * (cprod s f * cprod s g) = f i * (g i * cprod s f) * cprod s g := by
          simp only [mul_assoc]
      _ = _ := by rw [h1.eq]; simp only [mul_assoc]

theorem cprod_one : cprod s (fun _ => (1 : M)) = 1 := by
  rw [cprod, List.map_const']
  exact List.prod_replicate .. |>.trans (one_pow _)

theorem isUnit_cprod (h : ∀ i ∈ s, IsUnit (f i)) : IsUnit (cprod s f) := by
  have : ∀ l : List M, (∀ x ∈ l, IsUnit x) → IsUnit l.prod := fun l => by
    induction l with
    | nil => simp
    | cons x l ih =>
      intro h
      rw [List.prod_cons]
      exact (h x List.mem_cons_self).mul (ih fun y hy => h y (List.mem_cons_of_mem _ hy))
  refine this _ fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  exact h i (mem_toList.mp hi)

theorem cprod_mem {N : Submonoid M} (h : ∀ i ∈ s, f i ∈ N) : cprod s f ∈ N :=
  Submonoid.list_prod_mem _ fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact h i (mem_toList.mp hi)

end Monoid

end Products

/-! ### Families of operators with disjoint supports -/

section Ops
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {I : Type*} {s : Finset I} {Z : I → Finset V}
  {f g : I → Op V q}

theorem commute_of_supp (hZ : ∀ i j, i ≠ j → Disjoint (Z i) (Z j)) (hf : ∀ i, SupportedOn (Z i) (f i))
    (hg : ∀ i, SupportedOn (Z i) (g i)) : ∀ i j, i ≠ j → Commute (f i) (g j) := fun i j hij =>
  (hf i).commute (hg j) (hZ i j hij)

theorem supportedOn_cprod {W : Finset V} (h : ∀ i ∈ s, SupportedOn W (f i)) :
    SupportedOn W (cprod s f) := SupportedOn.list_prod fun A hA => by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hA
  exact h i (mem_toList.mp hi)

theorem conjTranspose_cprod (hc : ∀ i j, i ≠ j → Commute (f i) (f j)) :
    (cprod s f)ᴴ = cprod s fun i => (f i)ᴴ := by
  classical
  have hc' : ∀ i j, i ≠ j → Commute (f i)ᴴ (f j)ᴴ := fun i j hij => by
    have h := congrArg conjTranspose (hc j i hij.symm).eq
    rwa [conjTranspose_mul, conjTranspose_mul] at h
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 : Commute (f i)ᴴ (cprod s fun i => (f i)ᴴ) :=
      commute_cprod fun j hj => hc' i j fun e => hi (e ▸ hj)
    rw [cprod_insert hi hc, cprod_insert hi hc', conjTranspose_mul, ih, h1.eq]

theorem cprod_smul (c : I → ℂ) (hc : ∀ i j, i ≠ j → Commute (f i) (f j)) :
    cprod s (fun i => c i • f i) = (∏ i ∈ s, c i) • cprod s f := by
  classical
  have hc' : ∀ i j, i ≠ j → Commute (c i • f i) (c j • f j) := fun i j hij =>
    ((hc i j hij).smul_left _).smul_right _
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [cprod_insert hi hc', cprod_insert hi hc, prod_insert hi, ih, smul_mul_smul_comm]

/-- The product of conjugates on disjoint supports is the conjugate of the product. -/
theorem cprod_conj (hZ : ∀ i j, i ≠ j → Disjoint (Z i) (Z j)) (hf : ∀ i, SupportedOn (Z i) (f i))
    (hg : ∀ i, SupportedOn (Z i) (g i)) :
    cprod s (fun i => f i * g i * (f i)ᴴ) = cprod s f * cprod s g * (cprod s f)ᴴ := by
  classical
  have hf' : ∀ i, SupportedOn (Z i) (f i)ᴴ := fun i => (hf i).conjTranspose
  have hfg : ∀ i, SupportedOn (Z i) (f i * g i) := fun i => (hf i).mul (hg i)
  rw [cprod_mul (commute_of_supp hZ hfg hfg) (commute_of_supp hZ hf' hf') (commute_of_supp hZ hfg hf'),
    cprod_mul (commute_of_supp hZ hf hf) (commute_of_supp hZ hg hg) (commute_of_supp hZ hf hg),
    conjTranspose_cprod (commute_of_supp hZ hf hf)]

theorem posSemidef_mul_of_disjoint {A B : Op V q} {X Y : Finset V} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hX : SupportedOn X A) (hY : SupportedOn Y B) (h : Disjoint X Y) : (A * B).PosSemidef := by
  have hK := restrict_posSemidef X hA
  obtain ⟨C, hC⟩ : ∃ C, restrict X A = Cᴴ * C := by
    refine ⟨hermFn hK.1 Real.sqrt, ?_⟩
    rw [(hermFn_isHermitian _ _).eq, hermFn_mul]
    conv_lhs => rw [← hermFn_eq_spectral hK.1]
    exact (hermFn_congr_eig hK.1 fun i => Real.mul_self_sqrt (hK.eigenvalues_nonneg i)).symm
  have h1 : A = (embed X C)ᴴ * embed X C := by
    rw [← embed_restrict hX, hC, map_mul, embed_conjTranspose]
  have h2 := (supportedOn_embed X C).mul_comm hY h
  rw [h1, Matrix.mul_assoc, h2, ← Matrix.mul_assoc]
  exact hB.conjTranspose_mul_mul_same _

omit [Fintype V] in
theorem suppUnion_toList (Z : I → Finset V) (s : Finset I) : suppUnion Z s.toList = s.biUnion Z := by
  ext x
  simp [mem_suppUnion]

/-- A partial trace over separate regions acts on every factor. -/
theorem ptrace_cprod {G : I → Finset V} (hZ : ∀ i j, i ≠ j → Disjoint (Z i) (Z j))
    (hf : ∀ i, SupportedOn (Z i) (f i)) (hG : ∀ i, G i ⊆ Z i) :
    Transport.ptrace (s.biUnion G) (cprod s f) = cprod s fun i => Transport.ptrace (G i) (f i) := by
  classical
  have hp : ∀ i, SupportedOn (Z i) (Transport.ptrace (G i) (f i)) := fun i => by
    rw [Transport.ptrace_apply]
    exact (((hf i).expect (G i)).mono sdiff_subset).smul _
  induction s using Finset.induction_on with
  | empty => simp [Transport.ptrace_apply, expect_eq_self (SupportedOn.one _)]
  | insert i s hi ih =>
    have hd : Disjoint (Z i) (s.biUnion Z) :=
      (disjoint_biUnion_right _ _ _).mpr fun j hj => hZ i j fun e => hi (e ▸ hj)
    have hGs : s.biUnion G ⊆ s.biUnion Z := biUnion_mono fun j _ => hG j
    have h1 : SupportedOn (s.biUnion Z) (cprod s fun i => Transport.ptrace (G i) (f i)) :=
      supportedOn_cprod fun j hj => (hp j).mono (subset_biUnion_of_mem Z hj)
    rw [biUnion_insert, cprod_insert hi (commute_of_supp hZ hf hf),
      cprod_insert hi (commute_of_supp hZ hp hp), ← Insertion.ptrace_ptrace (hd.mono (hG i) hGs),
      Transport.ptrace_apply (s.biUnion G),
      expect_mul_left ((hf i).compl_of_disjoint (hd.mono_right hGs)), ← Matrix.mul_smul,
      ← Transport.ptrace_apply, ih, Transport.ptrace_apply (G i),
      expect_mul_right _ (h1.compl_of_disjoint (hd.symm.mono_right (hG i))), ← Matrix.smul_mul,
      ← Transport.ptrace_apply]

/-- A product of positive combinations is a positive combination of products. -/
theorem exists_expansion {Ξ : I → Type} [∀ i, Fintype (Ξ i)] (ξ₀ : ∀ i, Ξ i) {a : ∀ i, Ξ i → ℝ}
    (ha : ∀ i x, 0 ≤ a i x) {Q : ∀ i, Ξ i → Op V q} (hZ : ∀ i j, i ≠ j → Disjoint (Z i) (Z j))
    (hQ : ∀ i x, SupportedOn (Z i) (Q i x)) (s : Finset I) :
    ∃ (E : Type) (_ : Fintype E) (c : E → ℝ) (ξ : E → ∀ i, Ξ i), (∀ e, 0 ≤ c e) ∧
      cprod s (fun i => ∑ x, (a i x : ℂ) • Q i x) =
        ∑ e, (c e : ℂ) • cprod s fun i => Q i (ξ e i) := by
  classical
  have hS : ∀ i, SupportedOn (Z i) (∑ x, (a i x : ℂ) • Q i x) := fun i =>
    SupportedOn.sum fun x _ => (hQ i x).smul _
  induction s using Finset.induction_on with
  | empty => exact ⟨Unit, inferInstance, fun _ => 1, fun _ => ξ₀, fun _ => zero_le_one, by simp⟩
  | insert i s hi ih =>
    obtain ⟨E, _, c, ξ, hc, h⟩ := ih
    refine ⟨Ξ i × E, inferInstance, fun e => a i e.1 * c e.2, fun e => Function.update (ξ e.2) i e.1,
      fun e => mul_nonneg (ha _ _) (hc _), ?_⟩
    rw [cprod_insert hi (commute_of_supp hZ hS hS), h, Matrix.sum_mul, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    rw [Matrix.mul_sum]
    refine sum_congr rfl fun e _ => ?_
    have h1 : ∀ i', SupportedOn (Z i') (Q i' (Function.update (ξ e) i x i')) := fun i' => hQ _ _
    rw [cprod_insert hi (commute_of_supp hZ h1 h1), Function.update_self, smul_mul_smul_comm,
      Complex.ofReal_mul]
    congr 2
    exact cprod_congr fun j hj => by rw [Function.update_of_ne fun e : j = i => hi (e ▸ hj)]

/-- Supports off several regions. -/
theorem supportedOn_compl_biUnion {A : Op V q} (h : ∀ i ∈ s, SupportedOn (Z i)ᶜ A) :
    SupportedOn (s.biUnion Z)ᶜ A := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [biUnion_empty, compl_empty]; exact SupportedOn.univ A
  | insert i s hi ih =>
    rw [biUnion_insert, compl_union]
    exact (h i (mem_insert_self i s)).inter (ih fun j hj => h j (mem_insert_of_mem hj))

omit [Fintype V] [DecidableEq V] in
/-- A sum that is positive definite has at least one term. -/
theorem nonempty_of_posDef [NeZero q] {S : Op V q} (hS : S.PosDef) {E : Type*} [Fintype E] {f : E → Op V q}
    (h : S = ∑ x, f x) : Nonempty E := by
  by_contra hE
  rw [not_nonempty_iff] at hE
  rw [sum_of_isEmpty] at h
  have := hS.diag_pos (i := fun _ => 0)
  rw [h, Matrix.zero_apply] at this
  exact lt_irrefl _ this

/-- The weight `Tr_U [M† M g g†]` of an amplitude on `U` lies outside the inside `N` of the cut, if the part
of the cut in `N` is contained in `U`. -/
theorem supportedOn_weight {U W N : Finset V} {M g : Op V q} (hM : SupportedOn U M) (hg : SupportedOn W g)
    (h : W ∩ N ⊆ U) : SupportedOn (W \ N) (Transport.ptrace U (Mᴴ * M * (g * gᴴ))) := by
  rw [Transport.ptrace_apply]
  refine ((SupportedOn.expect (X := U ∪ W) (((hM.conjTranspose.mul hM).mono subset_union_left).mul
    ((hg.mul hg.conjTranspose).mono subset_union_right)) U).mono fun x hx => ?_).smul _
  obtain ⟨h1, h2⟩ := mem_sdiff.mp hx
  have h3 := (mem_union.mp h1).resolve_left h2
  exact mem_sdiff.mpr ⟨h3, fun h4 => h2 (h (mem_inter.mpr ⟨h3, h4⟩))⟩

/-- A gate is invertible. -/
theorem isUnit_op (g : Gate V q) : IsUnit g.op := ⟨⟨g.op, g.inv, g.op_inv, g.inv_op⟩, rfl⟩

/-- The similarity by an ordered product of gates is local, with the cost of the gates in the cone. This gives
the field `CutPass.transport`. -/
theorem transport_of_gprod {l : List (Gate V q)} {X F : Op V q} (hX : X = gprod l) {W W' : Finset V}
    (hW : cone l.reverse W ⊆ W') {c : Gate V q → ℝ} (hc : ∀ g ∈ hit l.reverse W, g.CostLE (c g)) {Λ : ℝ}
    (hΛ : 2 * ((hit l.reverse W).map c).sum ≤ Λ) (hF : SupportedOn W F) :
    SupportedOn W' (X * F * X⁻¹) ∧ ‖X * F * X⁻¹‖ ≤ Real.exp Λ * ‖F‖ := by
  rw [hX, inv_gprod]
  refine ⟨(supportedOn_conj_reverse l hF).mono hW, (norm_conj_reverse_le hF hc).trans ?_⟩
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hΛ) (norm_nonneg _)

end Ops

/-! ### Operators that split over disjoint parts -/

section Parts
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {κ : Type*} [Fintype κ] {D : κ → Finset V}
  {W W' : Finset V} {X Y : Op V q} {I : Type*} {s : Finset I}

/-- `X` is a product of operators on the parts `D c`. -/
def Parts (D : κ → Finset V) (X : Op V q) : Prop :=
  ∃ f : κ → Op V q, (∀ c, SupportedOn (D c) (f c)) ∧ X = cprod univ f

/-- `X` is a product of positive operators on the parts `D c ∩ W`. -/
def PosParts (D : κ → Finset V) (W : Finset V) (X : Op V q) : Prop :=
  ∃ f : κ → Op V q, (∀ c, (f c).PosSemidef ∧ SupportedOn (D c ∩ W) (f c)) ∧ X = cprod univ f

theorem cprod_eq_single {M : Type*} [Monoid M] {f : κ → M} (c₀ : κ) (h : ∀ c, c ≠ c₀ → f c = 1) :
    cprod univ f = f c₀ := by
  classical
  have hc : ∀ i j, i ≠ j → Commute (f i) (f j) := fun i j hij => by
    by_cases hi : i = c₀
    · rw [h j fun e => hij (hi.trans e.symm)]; exact Commute.one_right _
    · rw [h i hi]; exact Commute.one_left _
  rw [cprod_univ_eq {c₀} hc, cprod_singleton, cprod_congr (g := fun _ => 1) fun i hi =>
    h i (by simpa using hi), cprod_one, one_mul]

theorem Parts.of_supportedOn {c₀ : κ} (h : SupportedOn (D c₀) X) : Parts D X := by
  classical
  refine ⟨fun c => if c = c₀ then X else 1, fun c => ?_, ?_⟩
  · dsimp only
    split_ifs with hc
    exacts [hc ▸ h, SupportedOn.one _]
  · rw [cprod_eq_single c₀ fun c hc => if_neg hc, if_pos rfl]

theorem Parts.one : Parts D (1 : Op V q) := ⟨fun _ => 1, fun _ => SupportedOn.one _, cprod_one.symm⟩

theorem Parts.mul (hD : ∀ c c', c ≠ c' → Disjoint (D c) (D c')) (hX : Parts D X) (hY : Parts D Y) :
    Parts D (X * Y) := by
  classical
  obtain ⟨f, hf, rfl⟩ := hX
  obtain ⟨g, hg, rfl⟩ := hY
  exact ⟨fun c => f c * g c, fun c => (hf c).mul (hg c), (cprod_mul (commute_of_supp hD hf hf)
    (commute_of_supp hD hg hg) (commute_of_supp hD hf hg)).symm⟩

theorem Parts.cprod (hD : ∀ c c', c ≠ c' → Disjoint (D c) (D c')) {f : I → Op V q}
    (h : ∀ i ∈ s, Parts D (f i)) : Parts D (cprod s f) := by
  have : ∀ l : List (Op V q), (∀ x ∈ l, Parts D x) → Parts D l.prod := fun l => by
    induction l with
    | nil => exact fun _ => .one
    | cons x l ih =>
      intro h
      rw [List.prod_cons]
      exact (h x List.mem_cons_self).mul hD (ih fun y hy => h y (List.mem_cons_of_mem _ hy))
  refine this _ fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  exact h i (mem_toList.mp hi)

theorem PosParts.mono (h : PosParts D W X) (hW : W ⊆ W') : PosParts D W' X := by
  obtain ⟨f, hf, rfl⟩ := h
  exact ⟨f, fun c => ⟨(hf c).1, (hf c).2.mono (inter_subset_inter_left hW)⟩, rfl⟩

theorem PosParts.of_supportedOn {c₀ : κ} (hX : X.PosSemidef) (h : SupportedOn (D c₀ ∩ W) X) :
    PosParts D W X := by
  classical
  refine ⟨fun c => if c = c₀ then X else 1, fun c => ?_, ?_⟩
  · dsimp only
    split_ifs with hc
    exacts [hc ▸ ⟨hX, h⟩, ⟨.one, SupportedOn.one _⟩]
  · rw [cprod_eq_single c₀ fun c hc => if_neg hc, if_pos rfl]

theorem PosParts.one : PosParts D W (1 : Op V q) :=
  ⟨fun _ => 1, fun _ => ⟨.one, SupportedOn.one _⟩, cprod_one.symm⟩

theorem PosParts.mul (hD : ∀ c c', c ≠ c' → Disjoint (D c) (D c')) (hW : Disjoint W W')
    (hX : PosParts D W X) (hY : PosParts D W' Y) : PosParts D (W ∪ W') (X * Y) := by
  classical
  obtain ⟨f, hf, rfl⟩ := hX
  obtain ⟨g, hg, rfl⟩ := hY
  have hf' : ∀ c, SupportedOn (D c) (f c) := fun c => (hf c).2.mono inter_subset_left
  have hg' : ∀ c, SupportedOn (D c) (g c) := fun c => (hg c).2.mono inter_subset_left
  refine ⟨fun c => f c * g c, fun c => ⟨?_, ?_⟩, (cprod_mul (commute_of_supp hD hf' hf')
    (commute_of_supp hD hg' hg') (commute_of_supp hD hf' hg')).symm⟩
  · exact posSemidef_mul_of_disjoint (hf c).1 (hg c).1 (hf c).2 (hg c).2
      (hW.mono inter_subset_right inter_subset_right)
  · exact ((hf c).2.mono (inter_subset_inter_left subset_union_left)).mul
      ((hg c).2.mono (inter_subset_inter_left subset_union_right))

theorem PosParts.cprod (hD : ∀ c c', c ≠ c' → Disjoint (D c) (D c')) {Z : I → Finset V}
    (hZ : ∀ i j, i ≠ j → Disjoint (Z i) (Z j)) {f : I → Op V q} (hf : ∀ i, SupportedOn (Z i) (f i))
    (h : ∀ i ∈ s, PosParts D (Z i) (f i)) : PosParts D (s.biUnion Z) (cprod s f) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [cprod_empty]; exact .one
  | insert i s hi ih =>
    rw [cprod_insert hi (commute_of_supp hZ hf hf), biUnion_insert]
    refine (h i (mem_insert_self i s)).mul hD ?_ (ih fun j hj => h j (mem_insert_of_mem hj))
    exact (disjoint_biUnion_right _ _ _).mpr fun j hj => hZ i j fun e => hi (e ▸ hj)

theorem PosParts.conj (hD : ∀ c c', c ≠ c' → Disjoint (D c) (D c')) (hX : PosParts D W X)
    (hY : Parts D Y) : PosParts D univ (Y * X * Yᴴ) := by
  classical
  obtain ⟨f, hf, rfl⟩ := hX
  obtain ⟨g, hg, rfl⟩ := hY
  have hf' : ∀ c, SupportedOn (D c) (f c) := fun c => (hf c).2.mono inter_subset_left
  refine ⟨fun c => g c * f c * (g c)ᴴ, fun c => ⟨(hf c).1.mul_mul_conjTranspose_same _, ?_⟩,
    (cprod_conj hD hg hf').symm⟩
  rw [inter_univ]
  exact ((hg c).mul (hf' c)).mul (hg c).conjTranspose

end Parts

/-! ### Operators prepared by branches -/

section Prepared
open Insertion
variable {L : ℕ} [NeZero L] {q k m r : ℕ} {η : ℝ} {F R : Finset (Site L)} {a : Word (Site L) q}
  {X : Op (Site L) q}

/-- `X` is a positive combination of branch products with at most `k` layers, applied to one input. The sites
in `F` are still free: the gates do not touch them. The input has the letters of `a` off `F ∪ R`, and the
identity on `F ∪ R`. The sites in `R` will be the maximally mixed spins. -/
def Prepared (k r : ℕ) (η : ℝ) (F R : Finset (Site L)) (a : Word (Site L) q) (X : Op (Site L) q) : Prop :=
  ∃ (Z : Type) (_ : Fintype Z) (c : Z → ℝ) (G : Z → List (List (Gate (Site L) q))),
    (∀ z, 0 ≤ c z) ∧ (∀ z, IsBranch k r η (G z)) ∧ (∀ z, ∀ g ∈ (G z).flatten, Disjoint g.supp F) ∧
    X = ∑ z, (c z : ℂ) • (gprod (G z).flatten * blank (F ∪ R)ᶜ a * (gprod (G z).flatten)ᴴ)

theorem Prepared.sum {E : Type} [Fintype E] {p : E → ℝ} (hp : ∀ e, 0 ≤ p e) {X : E → Op (Site L) q}
    (h : ∀ e, Prepared k r η F R a (X e)) : Prepared k r η F R a (∑ e, (p e : ℂ) • X e) := by
  choose Z hZ c G hc hG hF hX using h
  refine ⟨Σ e, Z e, inferInstance, fun x => p x.1 * c x.1 x.2, fun x => G x.1 x.2,
    fun x => mul_nonneg (hp _) (hc _ _), fun x => hG _ _, fun x => hF _ _, ?_⟩
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun e _ => ?_
  rw [hX e, smul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [smul_smul, ← Complex.ofReal_mul]

/-- More layers in front of every branch. -/
theorem Prepared.conj {ls : List (List (Gate (Site L) q))} (hls : Layered m r ls)
    (hg : ∀ g ∈ ls.flatten, g.IsUnitary ∨ g.size ≤ η) (hF : ∀ g ∈ ls.flatten, Disjoint g.supp F)
    (h : Prepared k r η F R a X) :
    Prepared (m + k) r η F R a (gprod ls.flatten * X * (gprod ls.flatten)ᴴ) := by
  obtain ⟨Z, _, c, G, hc, hG, hGF, hX⟩ := h
  refine ⟨Z, inferInstance, c, fun z => ls ++ G z, hc, fun z => ⟨⟨?_, fun l hl => ?_⟩, fun g hg' => ?_⟩,
    fun z g hg' => ?_, ?_⟩
  · rw [List.length_append]; exact Nat.add_le_add hls.1 (hG z).1.1
  · rcases List.mem_append.mp hl with hl | hl
    · exact hls.2 l hl
    · exact (hG z).1.2 l hl
  · rw [List.flatten_append] at hg'
    rcases List.mem_append.mp hg' with hg' | hg'
    · exact hg g hg'
    · exact (hG z).2 g hg'
  · rw [List.flatten_append] at hg'
    rcases List.mem_append.mp hg' with hg' | hg'
    · exact hF g hg'
    · exact hGF z g hg'
  rw [hX, Matrix.mul_sum, Matrix.sum_mul]
  refine sum_congr rfl fun z _ => ?_
  rw [List.flatten_append, gprod_append, conjTranspose_mul (gprod _) (gprod _), Matrix.mul_smul,
    Matrix.smul_mul]
  simp only [Matrix.mul_assoc]

/-- One more layer in front of every branch. -/
theorem Prepared.layer {l : List (Gate (Site L) q)} (hl : DisjointLayer l)
    (hg : ∀ g ∈ l, DiamLE g.supp r ∧ (g.IsUnitary ∨ g.size ≤ η) ∧ Disjoint g.supp F)
    (h : Prepared k r η F R a X) : Prepared (k + 1) r η F R a (gprod l * X * (gprod l)ᴴ) := by
  have h1 : Prepared (1 + k) r η F R a (gprod [l].flatten * X * (gprod [l].flatten)ᴴ) :=
    h.conj (ls := [l]) ⟨le_rfl, fun l' hl' => by
        rw [List.mem_singleton] at hl'
        exact hl' ▸ ⟨hl, fun g hg' => (hg g hg').1⟩⟩
      (fun g hg' => (hg g (by simpa using hg')).2.1) fun g hg' => (hg g (by simpa using hg')).2.2
  rw [add_comm]
  simpa using h1

theorem Prepared.supportedOn (h : Prepared k r η F R a X) : SupportedOn Fᶜ X := by
  obtain ⟨Z, _, c, G, -, -, hGF, rfl⟩ := h
  refine SupportedOn.sum fun z _ => SupportedOn.smul _ ?_
  have h1 : SupportedOn Fᶜ (gprod (G z).flatten) := supportedOn_gprod fun g hg =>
    subset_compl_iff_disjoint_right.mpr (hGF z g hg)
  exact (h1.mul ((supportedOn_blank _ a).mono (compl_subset_compl.mpr subset_union_left))).mul
    h1.conjTranspose

/-- A product of unitaries on disjoint supports is one more layer. -/
theorem Prepared.unitaries {I : Type*} {s : Finset I} {Z : I → Finset (Site L)} {F R : Finset (Site L)}
    {U : I → Op (Site L) q} (hZ : ∀ i j, i ≠ j → Disjoint (Z i) (Z j)) (hU : ∀ i, SupportedOn (Z i) (U i))
    (hu : ∀ i, U i ∈ unitary (Op (Site L) q)) (hd : ∀ i ∈ s, DiamLE (Z i) r)
    (hF : ∀ i ∈ s, Disjoint (Z i) F) (h : Prepared k r η F R a X) :
    Prepared (k + 1) r η F R a (cprod s U * X * (cprod s U)ᴴ) := by
  let W : I → Gate (Site L) q := fun i => Gate.ofUnitary (Z i) (U i) (hU i) (hu i)
  have h1 : cprod s U = gprod (s.toList.map W) := by rw [gprod, List.map_map]; rfl
  rw [h1]
  refine h.layer ?_ fun g hg => ?_
  · rw [disjointLayer_map_iff]
    exact (nodup_toList _).pairwise_of_forall_ne fun i _ j _ hij => hZ i j hij
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    rw [mem_toList] at hi
    exact ⟨hd i hi, Or.inl (Gate.isUnitary_ofUnitary ..), hF i hi⟩

/-- Commuting weak changes are `c` more layers, if their supports have a coloring with `c` colors such that
supports of one color are disjoint. -/
theorem Prepared.colored {I : Type*} [Fintype I] {c : ℕ} {F₀ R : Finset (Site L)}
    {F : I → Gate (Site L) q} {color : I → Fin c}
    (hc : ∀ i j, i ≠ j → Commute (F i).op (F j).op)
    (hd : ∀ i j, i ≠ j → color i = color j → Disjoint (F i).supp (F j).supp)
    (hF : ∀ i, DiamLE (F i).supp r ∧ (F i).size ≤ η ∧ Disjoint (F i).supp F₀)
    (h : Prepared k r η F₀ R a X) : Prepared (c + k) r η F₀ R a
      (cprod univ (fun i => (F i).op) * X * (cprod univ fun i => (F i).op)ᴴ) := by
  let ls := levelLayers (fun i => (color i : ℕ)) c (univ : Finset I).toList
  have h1 : cprod univ (fun i => (F i).op) = gprod (ls.map (List.map F)).flatten := by
    rw [← List.map_flatten, gprod_levelLayers fun i _ => (color i).2]
    · rw [gprod, List.map_map]; rfl
    · exact (nodup_toList _).pairwise_of_forall_ne fun i _ j _ hij _ => hc i j hij
  have hmem : ∀ g ∈ (ls.map (List.map F)).flatten, ∃ i, g = F i := fun g hg => by
    rw [← List.map_flatten] at hg
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hg
    exact ⟨i, rfl⟩
  rw [h1]
  refine h.conj ⟨by rw [List.length_map, length_levelLayers], fun l hl => ?_⟩ (fun g hg => ?_)
    fun g hg => ?_
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
    obtain ⟨hs, b, hb⟩ := mem_levelLayers hm
    refine ⟨?_, fun g hg => ?_⟩
    · rw [disjointLayer_map_iff]
      exact (hs.nodup (nodup_toList _)).pairwise_of_forall_ne fun i hi j hj hij =>
        hd i j hij (Fin.ext ((hb i hi).trans (hb j hj).symm))
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hg
      exact (hF i).1
  · obtain ⟨i, rfl⟩ := hmem g hg
    exact Or.inr (hF i).2.1
  · obtain ⟨i, rfl⟩ := hmem g hg
    exact (hF i).2.2

/-- Some free sites `B` receive letters, and the free sites `M` are added to the mixed ones. -/
theorem Prepared.mul_blank {F' B M : Finset (Site L)} (h : Prepared k r η F R a X)
    (hF : F = F' ∪ (B ∪ M)) (hB : Disjoint B (F' ∪ (R ∪ M))) :
    Prepared k r η F' (R ∪ M) a (X * blank B a) := by
  obtain ⟨Z, _, c, G, hc, hG, hGF, rfl⟩ := h
  have hBF : B ⊆ F := by rw [hF]; exact subset_union_left.trans subset_union_right
  have hF' : F' ⊆ F := by rw [hF]; exact subset_union_left
  refine ⟨Z, inferInstance, c, G, hc, hG, fun z g hg => (hGF z g hg).mono_right hF', ?_⟩
  rw [Matrix.sum_mul]
  refine sum_congr rfl fun z _ => ?_
  have h1 : SupportedOn Bᶜ (gprod (G z).flatten) := supportedOn_gprod fun g hg =>
    subset_compl_iff_disjoint_right.mpr ((hGF z g hg).mono_right hBF)
  have h2 := h1.conjTranspose.mul_comm (supportedOn_blank B a) disjoint_compl_left
  have h3 : (F ∪ R)ᶜ ∪ B = (F' ∪ (R ∪ M))ᶜ := by
    ext x
    have h4 : x ∈ B → x ∉ F' ∪ (R ∪ M) := fun hx => disjoint_left.mp hB hx
    simp only [hF, mem_union, mem_compl, not_or] at h4 ⊢
    tauto
  rw [Matrix.smul_mul, Matrix.mul_assoc _ _ (blank B a), h2, ← h3, ← blank_mul_blank]
  simp only [Matrix.mul_assoc]

/-- When no free sites are left, the result is a branch sum. -/
theorem Prepared.branchSum [NeZero q] (h : Prepared k r η ∅ R a X)
    (hR : ∀ x, ∃ y ∈ R, Site.dist x y ≤ r) : BranchSum k r η X := by
  obtain ⟨Z, _, c, G, hc, hG, -, rfl⟩ := h
  have hq : (0 : ℝ) < (q : ℝ) ^ #R := pow_pos (Nat.cast_pos.mpr (NeZero.pos q)) _
  refine ⟨Z, inferInstance, fun z => c z * (q : ℝ) ^ #R, G, fun _ => a, fun _ => R,
    fun z => mul_nonneg (hc z) hq.le, hG, fun _ => hR, sum_congr rfl fun z _ => ?_⟩
  have h1 : inputDens a R = ((q : ℂ) ^ #R)⁻¹ • blank Rᶜ a := productOp_input a R
  have h2 : ((q : ℂ) ^ #R) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))
  rw [h1, empty_union, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  congr 1
  push_cast
  field_simp

/-- **Sources, step (e).** A product of positive operators on disjoint parts is prepared by one layer of
unitary gates. -/
theorem Prepared.of_posParts [NeZero q] {κ : Type*} [Fintype κ] {D : κ → Finset (Site L)}
    (hD : ∀ c c', c ≠ c' → Disjoint (D c) (D c')) (hr : ∀ c, DiamLE (D c) r) (hX : PosParts D univ X) :
    Prepared 1 r η (univ.biUnion D)ᶜ ∅ a X := by
  obtain ⟨f, hf, rfl⟩ := hX
  obtain ⟨n, c, W, hc, hW, hl, h⟩ := exists_sources (P := D) (Ω := f) (univ : Finset κ).toList
    (nodup_toList _) ((nodup_toList _).pairwise_of_forall_ne fun i _ j _ hij => hD i j hij)
    (fun i _ => (hf i).1) (fun i _ => (hf i).2.mono inter_subset_left) a
  refine ⟨Fin n, inferInstance, c, fun j => [(univ : Finset κ).toList.map (W j)], hc, fun j =>
    ⟨⟨le_rfl, fun l hl' => ?_⟩, fun g hg => ?_⟩, fun j g hg => ?_, ?_⟩
  · rw [List.mem_singleton] at hl'
    subst hl'
    refine ⟨hl j, fun g hg => ?_⟩
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hg
    rw [(hW j i).1]; exact hr i
  · rw [List.flatten_singleton] at hg
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hg
    exact Or.inl (hW j i).2
  · rw [List.flatten_singleton] at hg
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hg
    rw [(hW j i).1]
    exact disjoint_compl_right.mono_left (subset_biUnion_of_mem D (mem_univ i))
  · rw [cprod, h, suppUnion_toList]
    refine sum_congr rfl fun j _ => ?_
    rw [union_empty, compl_compl, List.flatten_singleton]

end Prepared

/-! ### The mesh -/

section Mesh
variable {n : ℕ}

/-- The junctions of the mesh. The squares are labelled by the same type: the square `(i, j)` has the
corners `(i, j)`, `(i + 1, j)`, `(i, j + 1)` and `(i + 1, j + 1)`. -/
abbrev Vtx (n : ℕ) := ZMod n × ZMod n

/-- The edges of the mesh. The edge `(v, false)` joins `v` and `v + (1, 0)`, and `(v, true)` joins `v` and
`v + (0, 1)`. -/
abbrev Edg (n : ℕ) := Vtx n × Bool

/-- The second end of an edge. The first end is `e.1`. -/
def tip (e : Edg n) : Vtx n := e.1 + if e.2 then (0, 1) else (1, 0)

/-- The first square at an edge. -/
def side1 (e : Edg n) : Vtx n := e.1

/-- The second square at an edge. -/
def side2 (e : Edg n) : Vtx n := e.1 - if e.2 then (1, 0) else (0, 1)

/-- The four squares around a junction. -/
def around (v : Vtx n) : Finset (Vtx n) := {v, v - (1, 0), v - (0, 1), v - (1, 1)}

theorem mem_around_self (v : Vtx n) : v ∈ around v := by simp [around]

theorem side1_mem_around (e : Edg n) : side1 e ∈ around e.1 := mem_around_self _

theorem side2_mem_around (e : Edg n) : side2 e ∈ around e.1 := by
  obtain ⟨v, b⟩ := e
  cases b <;> simp [side2, around]

theorem side2_ne_side1 (hn : 2 ≤ n) (e : Edg n) : side2 e ≠ side1 e := by
  haveI : Fact (1 < n) := ⟨hn⟩
  obtain ⟨v, b⟩ := e
  cases b <;> simp [side2, side1, Prod.ext_iff]

theorem supDist_self (v : Vtx n) : supDist v v = 0 := by
  simp [supDist, GateCalculus.cyc_eq_zero.mpr]

variable [NeZero n]

theorem supDist_sub_le (v : Vtx n) {a b : ZMod n} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    supDist v (v - (a, b)) ≤ 1 := by
  have key : ∀ {x : ZMod n}, x = 0 ∨ x = 1 → cyc x ≤ 1 := fun {x} hx => by
    rcases hx with rfl | rfl
    · rw [GateCalculus.cyc_eq_zero.mpr rfl]; exact zero_le_one
    · simpa using GateCalculus.cyc_intCast_le (L := n) 1
  simp only [supDist, Prod.fst_sub, Prod.snd_sub, sub_sub_cancel]
  exact max_le (key ha) (key hb)

theorem supDist_of_mem_around {v Q : Vtx n} (h : Q ∈ around v) : supDist v Q ≤ 1 := by
  simp only [around, mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [supDist_self]; exact zero_le_one
  · exact supDist_sub_le v (Or.inr rfl) (Or.inl rfl)
  · exact supDist_sub_le v (Or.inl rfl) (Or.inr rfl)
  · exact supDist_sub_le v (Or.inr rfl) (Or.inr rfl)

theorem supDist_of_common {v v' Q : Vtx n} (h : Q ∈ around v) (h' : Q ∈ around v') : supDist v v' ≤ 2 := by
  have h1 := SeparatedSigns.supDist_triangle v Q v'
  have h2 := supDist_of_mem_around h
  have h3 := supDist_of_mem_around h'
  rw [SeparatedSigns.supDist_comm] at h3
  omega

/-- A set in the four squares around a junction has a small diameter. -/
theorem diamLE_of_around {L r ρ : ℕ} {sq : Site L → Vtx n}
    (hsq : ∀ x y, Site.dist x y ≤ (supDist (sq x) (sq y) + 1) * r) (hρ : 3 * r ≤ ρ) {Z : Finset (Site L)}
    {v : Vtx n} (h : ∀ x ∈ Z, sq x ∈ around v) : DiamLE Z ρ := fun x hx y hy => by
  have h1 := supDist_of_mem_around (h x hx)
  have h2 := supDist_of_mem_around (h y hy)
  rw [SeparatedSigns.supDist_comm] at h1
  have h3 := SeparatedSigns.supDist_triangle (sq x) v (sq y)
  exact ((hsq x y).trans (Nat.mul_le_mul_right r (by omega))).trans hρ

/-- The exceptional positions form groups of diameter at most `d` at mutual distances larger than `w`. -/
def Clustered {I : Type*} (pos : I → Vtx n) (exc : Finset I) (d w : ℕ) : Prop :=
  ∃ g : I → ℕ, ∀ i ∈ exc, ∀ i' ∈ exc, (g i = g i' → supDist (pos i) (pos i') ≤ d) ∧
    (g i ≠ g i' → w < supDist (pos i) (pos i'))

/-- **Mixed spins, step (g).** A row of `d + 2` consecutive exceptional junctions would lie in one group.
So every junction has a good junction within distance `d + 1`. -/
theorem Clustered.exists_notMem {exc : Finset (Vtx n)} {d w : ℕ} (h : Clustered id exc d w) (hw : 1 ≤ w)
    (hn : 2 * d + 2 ≤ n) (v : Vtx n) : ∃ v' ∉ exc, supDist v v' ≤ d + 1 := by
  obtain ⟨g, hg⟩ := h
  by_contra hcon
  push Not at hcon
  -- the junctions of the row
  let p : ℕ → Vtx n := fun j => v + ((j : ZMod n), 0)
  have hcyc : ∀ j ≤ d + 1, cyc ((j : ℕ) : ZMod n) = j := fun j hj => by
    rw [cyc, ZMod.valMinAbs_natAbs_eq_min, ZMod.val_natCast_of_lt (by omega)]
    omega
  have hcomm : ∀ x : ZMod n, cyc (-x) = cyc x := fun x => by
    rw [cyc, cyc, ZMod.natAbs_valMinAbs_neg]
  have hp : ∀ j ≤ d + 1, supDist v (p j) = j := fun j hj => by
    simp only [supDist, p, Prod.fst_add, Prod.snd_add, sub_add_cancel_left, hcomm, hcyc j hj, neg_zero]
    rw [GateCalculus.cyc_eq_zero.mpr rfl]
    exact max_eq_left (Nat.zero_le _)
  have hmem : ∀ j ≤ d + 1, p j ∈ exc := fun j hj => by
    by_contra h1
    exact absurd (hcon _ h1) (by rw [hp j hj]; omega)
  have hgr : ∀ j ≤ d + 1, g (p j) = g (p 0) := by
    intro j
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih =>
      intro hj
      rw [← ih (by omega)]
      by_contra h1
      have h2 := (hg _ (hmem (j + 1) hj) _ (hmem j (by omega))).2 h1
      have h3 : supDist (id (p (j + 1))) (id (p j)) ≤ 1 := by
        simp only [supDist, p, id, Prod.fst_add, Prod.snd_add, add_sub_add_left_eq_sub, Nat.cast_add,
          Nat.cast_one, add_sub_cancel_left, sub_self]
        rw [GateCalculus.cyc_eq_zero.mpr rfl]
        have := GateCalculus.cyc_intCast_le (L := n) 1
        simpa using this
      omega
  have h1 := (hg _ (hmem 0 (by omega)) _ (hmem (d + 1) le_rfl)).1 (hgr (d + 1) le_rfl).symm
  have h2 : p 0 = v := by simp [p]
  rw [h2, id, id, hp (d + 1) le_rfl] at h1
  omega

/-- **Components, step (d).** Two squares are linked if both lie around one exceptional junction, or both at
one exceptional edge. The groups of exceptional junctions have diameter at most `d₁` and distance larger than
`2`. The groups of exceptional edges have diameter at most `d₂` and distance larger than `d₁ + 4`. Then the
components have diameter at most `2 d₁ + d₂ + 6`. They are the level sets of the labelling `lab`. -/
theorem exists_labels {ι : Type*} {exc₁ : Finset (Vtx n)} {exc₂ : Finset ι} (E : ι → Edg n)
    {d₁ d₂ w₁ w₂ : ℕ} (h₁ : Clustered id exc₁ d₁ w₁) (hw₁ : 2 ≤ w₁)
    (h₂ : Clustered (fun e => (E e).1) exc₂ d₂ w₂) (hw₂ : d₁ + 4 ≤ w₂) :
    ∃ lab : Vtx n → Vtx n, (∀ v ∈ exc₁, ∀ Q ∈ around v, lab Q = lab v) ∧
      (∀ e ∈ exc₂, lab (side1 (E e)) = lab (side2 (E e))) ∧
      ∀ Q Q', lab Q = lab Q' → supDist Q Q' ≤ 2 * d₁ + d₂ + 6 := by
  obtain ⟨g₁, h₁⟩ := h₁
  obtain ⟨g₂, h₂⟩ := h₂
  simp only [id] at h₁
  dsimp only at h₂
  let atE : Vtx n → ι → Prop := fun Q e => Q = side1 (E e) ∨ Q = side2 (E e)
  let Link : Vtx n → Vtx n → Prop := fun Q Q' =>
    (∃ v ∈ exc₁, Q ∈ around v ∧ Q' ∈ around v) ∨ ∃ e ∈ exc₂, atE Q e ∧ atE Q' e
  have hatE : ∀ {Q e}, atE Q e → Q ∈ around (E e).1 := fun {Q e} h => by
    rcases h with rfl | rfl
    exacts [side1_mem_around _, side2_mem_around _]
  have hsymm : ∀ {Q Q'}, Link Q Q' → Link Q' Q := fun h => by
    rcases h with ⟨v, hv, h1, h2⟩ | ⟨e, he, h1, h2⟩
    exacts [Or.inl ⟨v, hv, h2, h1⟩, Or.inr ⟨e, he, h2, h1⟩]
  -- a property that is preserved by links is constant on components
  have hind : ∀ p : Vtx n → Prop, (∀ Q Q', Link Q Q' → p Q → p Q') →
      ∀ {Q Q'}, Relation.EqvGen Link Q Q' → (p Q ↔ p Q') := fun p hp Q Q' h => by
    induction h with
    | rel Q Q' h => exact ⟨hp Q Q' h, hp Q' Q (hsymm h)⟩
    | refl Q => exact Iff.rfl
    | symm Q Q' _ ih => exact ih.symm
    | trans Q Q' Q'' _ _ ih1 ih2 => exact ih1.trans ih2
  -- junctions with a common square are in one group
  have hg₁ : ∀ {v v' Q}, v ∈ exc₁ → v' ∈ exc₁ → Q ∈ around v → Q ∈ around v' → g₁ v = g₁ v' := by
    intro v v' Q hv hv' h h'
    by_contra hne
    have := (h₁ v hv v' hv').2 hne
    have := supDist_of_common h h'
    omega
  -- the square `Q` is attached to the edge `e`, directly or through one group of junctions
  let Att : Vtx n → ι → Prop := fun Q e => atE Q e ∨
    ∃ v ∈ exc₁, ∃ v' ∈ exc₁, g₁ v = g₁ v' ∧ Q ∈ around v ∧ supDist v' (E e).1 ≤ 2
  have hAtt : ∀ {Q e}, Att Q e → supDist Q (E e).1 ≤ d₁ + 3 := by
    intro Q e h
    rcases h with h | ⟨v, hv, v', hv', hvv', h, h'⟩
    · have := supDist_of_mem_around (hatE h)
      rw [SeparatedSigns.supDist_comm] at this
      omega
    · have a1 := supDist_of_mem_around h
      rw [SeparatedSigns.supDist_comm] at a1
      have a2 := (h₁ v hv v' hv').1 hvv'
      have a3 := SeparatedSigns.supDist_triangle Q v v'
      have a4 := SeparatedSigns.supDist_triangle Q v' (E e).1
      omega
  have hclose : ∀ {Q e e'}, e ∈ exc₂ → e' ∈ exc₂ → Att Q e → atE Q e' → g₂ e' = g₂ e := by
    intro Q e e' he he' h h'
    by_contra hne
    have a1 := (h₂ e' he' e he).2 hne
    have a2 := supDist_of_mem_around (hatE h')
    rcases h with h | ⟨v, hv, v', hv', hvv', h, h''⟩
    · have := supDist_of_common (hatE h') (hatE h)
      omega
    · have a3 := supDist_of_common (hatE h') h
      have a4 := (h₁ v hv v' hv').1 hvv'
      have a5 := SeparatedSigns.supDist_triangle (E e').1 v v'
      have a6 := SeparatedSigns.supDist_triangle (E e').1 v' (E e).1
      omega
  let p : ι → Vtx n → Prop := fun e₀ Q => ∃ e ∈ exc₂, g₂ e = g₂ e₀ ∧ Att Q e
  have hp : ∀ e₀ Q Q', Link Q Q' → p e₀ Q → p e₀ Q' := by
    rintro e₀ Q Q' hQ ⟨e, he, hge, h⟩
    rcases hQ with ⟨v, hv, hQ, hQ'⟩ | ⟨e', he', hQ, hQ'⟩
    · refine ⟨e, he, hge, Or.inr ?_⟩
      rcases h with h | ⟨v₁, hv₁, v₂, hv₂, hvv, h, h'⟩
      · exact ⟨v, hv, v, hv, rfl, hQ', supDist_of_common hQ (hatE h)⟩
      · exact ⟨v, hv, v₂, hv₂, (hg₁ hv hv₁ hQ h).trans hvv, hQ', h'⟩
    · exact ⟨e', he', (hclose he he' h hQ).trans hge, Or.inl hQ'⟩
  let S : Setoid (Vtx n) := Relation.EqvGen.setoid Link
  have hS : ∀ {Q Q'}, (Quotient.mk S Q).out = (Quotient.mk S Q').out ↔ Relation.EqvGen Link Q Q' :=
    fun {Q Q'} => by rw [Quotient.out_inj, Quotient.eq]; rfl
  refine ⟨fun Q => (Quotient.mk S Q).out, fun v hv Q hQ => ?_, fun e he => ?_, fun Q Q' hQ => ?_⟩
  · exact hS.mpr (.rel _ _ (Or.inl ⟨v, hv, hQ, mem_around_self v⟩))
  · exact hS.mpr (.rel _ _ (Or.inr ⟨e, he, Or.inl rfl, Or.inr rfl⟩))
  rw [hS] at hQ
  by_cases hA : ∃ e₀, p e₀ Q
  · obtain ⟨e₀, he₀⟩ := hA
    obtain ⟨e', he', hge', h'⟩ := (hind _ (hp e₀) hQ).mp he₀
    obtain ⟨e, he, hge, h⟩ := he₀
    have a1 := hAtt h
    have a2 := hAtt h'
    rw [SeparatedSigns.supDist_comm] at a2
    have a3 := (h₂ e he e' he').1 (hge.trans hge'.symm)
    have a4 := SeparatedSigns.supDist_triangle Q (E e).1 (E e').1
    have a5 := SeparatedSigns.supDist_triangle Q (E e').1 Q'
    omega
  · push Not at hA
    have h3 := (hind (fun R => R = Q ∨ ∃ v ∈ exc₁, ∃ v' ∈ exc₁, g₁ v = g₁ v' ∧ R ∈ around v ∧ Q ∈ around v')
      (fun R R' hR h => ?_) hQ).mp (Or.inl rfl)
    · rcases h3 with rfl | ⟨v, hv, v', hv', hvv', h, h'⟩
      · rw [supDist_self]; exact Nat.zero_le _
      · have a1 := supDist_of_mem_around h
        have a2 := supDist_of_mem_around h'
        rw [SeparatedSigns.supDist_comm] at a2
        have a3 := (h₁ v' hv' v hv).1 hvv'.symm
        have a4 := SeparatedSigns.supDist_triangle Q v' v
        have a5 := SeparatedSigns.supDist_triangle Q v Q'
        omega
    · rcases hR with ⟨v, hv, hR, hR'⟩ | ⟨e, he, hR, hR'⟩
      · rcases h with rfl | ⟨v₁, hv₁, v₂, hv₂, hvv, h, h'⟩
        · exact Or.inr ⟨v, hv, v, hv, rfl, hR', hR⟩
        · exact Or.inr ⟨v, hv, v₂, hv₂, (hg₁ hv hv₁ hR h).trans hvv, hR', h'⟩
      · exfalso
        refine hA e ⟨e, he, rfl, ?_⟩
        rcases h with rfl | ⟨v₁, hv₁, v₂, hv₂, hvv, h, h'⟩
        · exact Or.inl hR
        · exact Or.inr ⟨v₂, hv₂, v₁, hv₁, hvv.symm, h', supDist_of_common h (hatE hR)⟩

end Mesh

end Assembly
end GibbsDepth
