import GibbsDepth.FirstPass
import LocalExpectations.Passes
import LocalExpectations.UniformLocality
import LocalExpectations.UniformTerms

/-!
# The first pass with uniform bounds and local data

`GibbsDepth.exists_firstPass` gives the cuts at all disks of the mesh. This file repeats its proof and keeps
the bounds that the labels of the measurement need. All of them depend only on the pitch `m`, on the bound `b`
of the interaction and on its range, and not on the size of the torus.
* The matrices `K v` and their inverses are bounded by Proposition 10 of the thermal decomposition.
* The reference `S v` is a positive combination of the outside weights of finitely many opened disks. These
  weights are comparable to multiples of the identity (`exists_weight_bounds`), because the ratio at the cut
  is bounded. So `exists_disk_reference` replaces the combination by one with a bounded number of terms that
  are all bounded below. The error increases from `δ / 2` to `δ`.

**Locality.** The mesh is the same for all Hamiltonians. The gates, the weights and the replacements at a
junction `v` are chosen for the restriction `nearJunction H v` of the Hamiltonian to the terms near `v`. By
`UniformLocality.disk_linked` they satisfy the relations of the pass for `H` as well. So they are functions of
the terms near `v`.

**Main results**
* `IsReference K S δ B`: the operator `S` agrees with `K K†` up to the relative error `δ`, with bounds that
  depend on `B`. `isReference_of_change`: this property is stable under small changes of `S`.
* `exists_disk_reference`, `exists_corridor_reference`: the new references of the two passes.
* `DiskOps`, `DiskOps.pass`, `DiskOps.diskPass`: the first pass for given gates, weights and replacements.
* `exists_disk_data`: the gates, weights and replacements at one disk, with uniform bounds.
* `exists_uniformFirstPass`: the first pass for all Hamiltonians, with uniform bounds and local data.
* `exists_disk_data_sized`, `exists_uniformFirstPass_sized`: the same with explicit bounds. The logarithms of
  all bounds are at most a multiple of `(1 + b) (m + 1)²`.
-/

noncomputable section
open Matrix Finset GibbsDepth
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace LocalExpectations.UniformFirstPass
open Assembly CkgGap UniformTerms

/-! ### References -/

section References
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {K S S' X : Op V q} {δ δ' B c η : ℝ}

/-- Bounds for the reference of a cut from bounds for the matrix `K`. -/
theorem reference_bounds (hS : S.PosSemidef) (hδ : δ ≤ 1 / 2) (hB : 1 ≤ B) (hu : IsUnit K) (h₁ : ‖K‖ ≤ B)
    (h₂ : ‖K⁻¹‖ ≤ B) (l : ((1 - δ : ℝ) : ℂ) • S ≤ K * Kᴴ) (u : K * Kᴴ ≤ ((1 + δ : ℝ) : ℂ) • S) :
    ‖S‖ ≤ 2 * B ^ 2 ∧ (((2 * B ^ 2)⁻¹ : ℝ) : ℂ) • (1 : Op V q) ≤ S := by
  constructor
  · have h₃ : ((1 / 2 : ℝ) : ℂ) • S ≤ K * Kᴴ := (OrderOnSpins.smul_mono_left hS (by linarith)).trans l
    have h₄ := norm_le_of_le (posSemidef_smul_nonneg hS (by norm_num)) h₃
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)] at h₄
    have h₅ : ‖K * Kᴴ‖ ≤ B ^ 2 := by
      refine (norm_mul_le _ _).trans ?_
      rw [← star_eq_conjTranspose, norm_star, sq]
      exact mul_le_mul h₁ h₁ (norm_nonneg _) (by linarith)
    linarith
  · have h₃ := (smul_one_le_mul_adj hu (by linarith) h₂).trans
      (u.trans (OrderOnSpins.smul_mono_left hS (by linarith : 1 + δ ≤ 2)))
    have h₄ := OrderOnSpins.smul_mono_right h₃ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul] at h₄
    rw [show (1 / 2 : ℝ) * 2 = 1 by norm_num, Complex.ofReal_one, one_smul] at h₄
    rwa [show (2 * B ^ 2)⁻¹ = 1 / 2 * (B ^ 2)⁻¹ by rw [mul_inv]; norm_num]

/-- A small increase of the reference changes the relative order only a little. -/
theorem order_of_change (hS : S.PosSemidef) (h0 : 0 ≤ δ') (h : δ' ≤ δ) (h1 : δ ≤ 1)
    (hc : (c : ℂ) • (1 : Op V q) ≤ S) (hη0 : 0 ≤ η) (hη : η ≤ (δ - δ') * c)
    (l : ((1 - δ' : ℝ) : ℂ) • S ≤ X) (u : X ≤ ((1 + δ' : ℝ) : ℂ) • S) (h₁ : S ≤ S')
    (h₂ : S' ≤ S + (η : ℂ) • 1) : ((1 - δ : ℝ) : ℂ) • S' ≤ X ∧ X ≤ ((1 + δ : ℝ) : ℂ) • S' := by
  have hS' : S'.PosSemidef := nonneg_iff_posSemidef.mp ((nonneg_iff_posSemidef.mpr hS).trans h₁)
  constructor
  · calc ((1 - δ : ℝ) : ℂ) • S' ≤ ((1 - δ : ℝ) : ℂ) • (S + (η : ℂ) • 1) :=
          OrderOnSpins.smul_mono_right h₂ (by linarith)
      _ = ((1 - δ : ℝ) : ℂ) • S + (((1 - δ) * η : ℝ) : ℂ) • 1 := by
          rw [smul_add, smul_smul, ← Complex.ofReal_mul]
      _ ≤ ((1 - δ : ℝ) : ℂ) • S + (((δ - δ') * c : ℝ) : ℂ) • 1 :=
          add_le_add_right (OrderOnSpins.smul_mono_left PosSemidef.one (le_trans (by nlinarith) hη)) _
      _ = ((1 - δ : ℝ) : ℂ) • S + ((δ - δ' : ℝ) : ℂ) • ((c : ℂ) • 1) := by
          rw [smul_smul, ← Complex.ofReal_mul]
      _ ≤ ((1 - δ : ℝ) : ℂ) • S + ((δ - δ' : ℝ) : ℂ) • S :=
          add_le_add_right (OrderOnSpins.smul_mono_right hc (by linarith)) _
      _ = ((1 - δ' : ℝ) : ℂ) • S := by
          rw [← add_smul, ← Complex.ofReal_add, show 1 - δ + (δ - δ') = 1 - δ' by ring]
      _ ≤ X := l
  · exact (u.trans (OrderOnSpins.smul_mono_right h₁ (by linarith))).trans
      (OrderOnSpins.smul_mono_left hS' (by linarith))

/-- The properties of the reference `S` of a cut with the matrix `K`, where `B` bounds `K` and its inverse. -/
structure IsReference (K S : Op V q) (δ B : ℝ) : Prop where
  norm_le : ‖S‖ ≤ 2 * B ^ 2 + 1
  ge : (((2 * B ^ 2)⁻¹ : ℝ) : ℂ) • (1 : Op V q) ≤ S
  order_le : ((1 - δ : ℝ) : ℂ) • S ≤ K * Kᴴ
  le_order : K * Kᴴ ≤ ((1 + δ : ℝ) : ℂ) • S

/-- A reference with the error `δ'` is one with every larger error. -/
theorem IsReference.mono (h : IsReference K S δ' B) (hδ : δ' ≤ δ) : IsReference K S δ B := by
  have hS : S.PosSemidef := by
    have h₁ := OrderOnSpins.smul_mono_left (S := (1 : Op V q)) PosSemidef.one
      (by positivity : (0 : ℝ) ≤ (2 * B ^ 2)⁻¹)
    rw [Complex.ofReal_zero, zero_smul] at h₁
    exact nonneg_iff_posSemidef.mp (h₁.trans h.ge)
  exact ⟨h.norm_le, h.ge, (OrderOnSpins.smul_mono_left hS (by linarith)).trans h.order_le,
    h.le_order.trans (OrderOnSpins.smul_mono_left hS (by linarith))⟩

/-- An operator that is slightly larger than a reference is a reference with a slightly larger error. -/
theorem isReference_of_change (hS : S.PosSemidef) (h0 : 0 ≤ δ') (hδ' : δ' ≤ 1 / 2) (h : δ' ≤ δ) (h1 : δ ≤ 1)
    (hB : 1 ≤ B) (hu : IsUnit K) (hK : ‖K‖ ≤ B) (hK' : ‖K⁻¹‖ ≤ B) (l : ((1 - δ' : ℝ) : ℂ) • S ≤ K * Kᴴ)
    (u : K * Kᴴ ≤ ((1 + δ' : ℝ) : ℂ) • S) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hη : η ≤ (δ - δ') * (2 * B ^ 2)⁻¹)
    (h₁ : S ≤ S') (h₂ : S' ≤ S + (η : ℂ) • 1) : IsReference K S' δ B := by
  obtain ⟨b₁, b₂⟩ := reference_bounds hS hδ' hB hu hK hK' l u
  obtain ⟨o₁, o₂⟩ := order_of_change hS h0 h h1 b₂ hη0 hη l u h₁ h₂
  refine ⟨?_, b₂.trans h₁, o₁, o₂⟩
  have hS' : S'.PosSemidef := nonneg_iff_posSemidef.mp ((nonneg_iff_posSemidef.mpr hS).trans h₁)
  exact ((norm_le_of_le hS' h₂).trans (norm_add_le _ _)).trans
    (add_le_add b₁ ((norm_smul_one_le hη0).trans hη1))

/-- The conditions on one pass follow from bounds for the matrices `K` and from the references. -/
theorem passBounds_of {I : Type*} [Fintype I] {Λ : ℝ} {n : ℕ} {P : CutPass V q I δ Λ n} (hB : 1 ≤ B)
    (hu : ∀ i, IsUnit (P.K i)) (h₁ : ∀ i, ‖P.K i‖ ≤ B) (h₂ : ∀ i, ‖(P.K i)⁻¹‖ ≤ B)
    (h : ∀ i, IsReference (P.K i) (P.S i) δ B) {B' : ℝ} (hB' : 2 * B ^ 2 + 1 ≤ B') : PassBounds P B' := by
  have hBB : B ≤ B' := le_trans (by nlinarith) hB'
  refine ⟨hu, fun i => (h₁ i).trans hBB, fun i => (h₂ i).trans hBB, fun i => (h i).norm_le.trans hB',
    fun i => (OrderOnSpins.smul_mono_left PosSemidef.one ?_).trans (h i).ge⟩
  exact inv_anti₀ (by positivity) (by linarith)

/-- The partial trace of `M† M X` is monotone in `X`. -/
theorem ptrace_mono {U : Finset V} {M X Y : Op V q} (hM : SupportedOn U M) (h : X ≤ Y) :
    Transport.ptrace U (Mᴴ * M * X) ≤ Transport.ptrace U (Mᴴ * M * Y) := by
  have h₁ : ∀ X : Op V q, Transport.ptrace U (Mᴴ * M * X) = Transport.ptrace U (M * X * Mᴴ) := fun X => by
    rw [Matrix.mul_assoc, Transport.ptrace_mul_comm hM.conjTranspose]
  rw [Matrix.le_iff, h₁, h₁, ← map_sub, ← Matrix.sub_mul, ← Matrix.mul_sub, Transport.ptrace_apply]
  have h₂ := expect_posSemidef U ((Matrix.le_iff.mp h).mul_mul_conjTranspose_same M)
  have h₃ := posSemidef_smul_nonneg h₂ (pow_nonneg (Nat.cast_nonneg q) #U : (0 : ℝ) ≤ (q : ℝ) ^ #U)
  rwa [show (((q : ℝ) ^ #U : ℝ) : ℂ) = (q : ℂ) ^ #U by push_cast; rfl] at h₃

/-- The weight of one replacement is comparable to a multiple of the identity. -/
theorem exists_weight_bounds [NeZero q] {U : Finset V} {M g : Op V q} (hM : SupportedOn U M) (hu : IsUnit M)
    (hg : IsUnit g) (hc : 1 ≤ c) (h₁ : ‖g‖ ≤ c) (h₂ : ‖g⁻¹‖ ≤ c) : ∃ τ : ℝ, 0 < τ ∧
      (((c ^ 2)⁻¹ * τ : ℝ) : ℂ) • (1 : Op V q) ≤ Transport.ptrace U (Mᴴ * M * (g * gᴴ)) ∧
      Transport.ptrace U (Mᴴ * M * (g * gᴴ)) ≤ ((c ^ 2 * τ : ℝ) : ℂ) • (1 : Op V q) := by
  haveI : Nonempty (Word V q) := ⟨fun _ => 0⟩
  obtain ⟨τ, hτ, h⟩ := exists_trace_inside hM hu.ne_zero
  have key : ∀ r : ℝ, Transport.ptrace U (Mᴴ * M * ((r : ℂ) • 1)) = ((r * τ : ℝ) : ℂ) • (1 : Op V q) :=
    fun r => by rw [Matrix.mul_smul, Matrix.mul_one, map_smul, h, smul_smul, ← Complex.ofReal_mul]
  have h₃ : g * gᴴ ≤ ((c ^ 2 : ℝ) : ℂ) • (1 : Op V q) := by
    refine le_smul_one (isHermitian_mul_conjTranspose_self _) ((norm_mul_le _ _).trans ?_)
    rw [← star_eq_conjTranspose, norm_star, sq]
    exact mul_le_mul h₁ h₁ (norm_nonneg _) (by linarith)
  refine ⟨τ, hτ, ?_, ?_⟩
  · rw [← key]; exact ptrace_mono hM (smul_one_le_mul_adj hg (by linarith) h₂)
  · rw [← key]; exact ptrace_mono hM h₃

/-- The lower bound for the terms in the reference of a disk. -/
def diskLow (q n₀ : ℕ) (δ B c : ℝ) : ℝ :=
  δ / 2 * (2 * B ^ 2)⁻¹ / (termNumber q n₀ * c ^ 2) * (c ^ 2)⁻¹

omit [Fintype V] [DecidableEq V] in
theorem one_le_termNumber (q n₀ : ℕ) : (1 : ℝ) ≤ termNumber q n₀ := by
  rw [termNumber]; exact_mod_cast Nat.le_add_left 1 _

omit [Fintype V] [DecidableEq V] in
theorem diskLow_pos {n₀ : ℕ} (hδ : 0 < δ) (hB : 1 ≤ B) (hc : 1 ≤ c) : 0 < diskLow q n₀ δ B c := by
  have := one_le_termNumber q n₀
  unfold diskLow
  positivity

omit [Fintype V] [DecidableEq V] in
/-- The size of the lower bound for the terms in the reference of a disk. -/
theorem inv_diskLow_le {m : ℕ} {X β γ : ℝ} (hX : ((m : ℝ) + 1) ^ 2 ≤ X) (hδ : 0 < δ) (hB0 : 0 < B)
    (hc0 : 0 < c) (hB : 2 * B ^ 2 ≤ Real.exp (β * X)) (hc : c ≤ Real.exp (γ * X)) :
    (diskLow q (m ^ 2) δ B c)⁻¹ ≤ Real.exp ((2 / δ + β + 2 * q + 2 + 4 * γ) * X) := by
  have hX1 : 1 ≤ X := le_trans (by nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]) hX
  have hN := one_le_termNumber q (m ^ 2)
  have e : (diskLow q (m ^ 2) δ B c)⁻¹ =
      2 / δ * (2 * B ^ 2) * termNumber q (m ^ 2) * (c * c * (c * c)) := by
    unfold diskLow
    field_simp
  rw [e]
  have h₁ := mul_le_exp_mul (by positivity) (le_exp_mul (by positivity : 0 ≤ 2 / δ) hX1) hB
  have h₂ := mul_le_exp_mul (by positivity) h₁ (termNumber_le_exp q m hX)
  have h₃ := mul_le_exp_mul hc0.le hc hc
  exact (mul_le_exp_mul (by positivity) h₂ (mul_le_exp_mul (by positivity) h₃ h₃)).trans
    (exp_mul_mono (by linarith) (by linarith))

/-- **The reference of a disk with uniform bounds.** If a positive combination of the weights `W j` is a
reference for `K` with the error `δ / 2`, then a combination of `termNumber q n₀` of them is a reference with
the error `δ`, and all its terms are bounded below. -/
theorem exists_disk_reference [NeZero q] {Z : Finset V} {n₀ n : ℕ} {W : Fin n → Op V q}
    (hW : ∀ j, SupportedOn Z (W j)) (hZ : #Z ≤ n₀) {a : Fin n → ℝ} (ha : ∀ j, 0 ≤ a j) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hB : 1 ≤ B) (hc : 1 ≤ c) (hWb : ∀ j, ∃ τ : ℝ, 0 < τ ∧
      (((c ^ 2)⁻¹ * τ : ℝ) : ℂ) • (1 : Op V q) ≤ W j ∧ W j ≤ ((c ^ 2 * τ : ℝ) : ℂ) • (1 : Op V q))
    (hS : (∑ j, (a j : ℂ) • W j).PosDef) (hu : IsUnit K) (hK : ‖K‖ ≤ B) (hK' : ‖K⁻¹‖ ≤ B)
    (l : ((1 - δ / 2 : ℝ) : ℂ) • (∑ j, (a j : ℂ) • W j) ≤ K * Kᴴ)
    (u : K * Kᴴ ≤ ((1 + δ / 2 : ℝ) : ℂ) • ∑ j, (a j : ℂ) • W j) :
    ∃ (i : Fin (termNumber q n₀) → Fin n) (w : Fin (termNumber q n₀) → ℝ), (∀ j, 0 ≤ w j) ∧
      (∀ j, ((diskLow q n₀ δ B c : ℝ) : ℂ) • (1 : Op V q) ≤ (w j : ℂ) • W (i j)) ∧
      IsReference K (∑ j, (w j : ℂ) • W (i j)) δ B := by
  haveI : Nonempty (Fin n) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h8 := hS.diag_pos (i := fun _ => 0)
    rw [sum_of_isEmpty] at h8
    exact lt_irrefl _ h8
  have hN := one_le_termNumber q n₀
  choose τ hτ hW₁ hW₂ using hWb
  set ε : ℝ := δ / 2 * (2 * B ^ 2)⁻¹ / (termNumber q n₀ * c ^ 2) with hε
  have hε0 : 0 < ε := by positivity
  have hεN : termNumber q n₀ * (ε * c ^ 2) = δ / 2 * (2 * B ^ 2)⁻¹ := by rw [hε]; field_simp
  have hB2 : (2 * B ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have hB3 : 0 < (2 * B ^ 2)⁻¹ := by positivity
  obtain ⟨i, w, h8, h9, h10, h11⟩ := exists_disk_terms hW hZ ha hτ (by positivity) hε0.le hW₁ hW₂
  refine ⟨i, w, h8, h9, isReference_of_change (δ' := δ / 2) hS.posSemidef (by linarith) (by linarith)
    (by linarith) hδ1 hB hu hK hK' l u (by positivity) ?_ ?_ h10 h11⟩
  · rw [hεN]; nlinarith
  · rw [hεN]; linarith

/-- **The reference of a corridor with uniform bounds.** If a positive combination of products on two sides
is a reference for `K`, then a sum of `termNumber q n₀` products of operators that are bounded below is a
reference with a slightly larger error. -/
theorem exists_corridor_reference [NeZero q] {Z₁ Z₂ : Finset V} {n₀ n : ℕ} {P₁ P₂ : Fin n → Op V q}
    (h₁ : ∀ j, (P₁ j).PosSemidef ∧ SupportedOn Z₁ (P₁ j))
    (h₂ : ∀ j, (P₂ j).PosSemidef ∧ SupportedOn Z₂ (P₂ j))
    (hd : Disjoint Z₁ Z₂) (hZ : #(Z₁ ∪ Z₂) ≤ n₀) {a : Fin n → ℝ} (ha : ∀ j, 0 ≤ a j) (h0 : 0 ≤ δ')
    (hδ' : δ' ≤ 1 / 2) (h : δ' ≤ δ) (hδ1 : δ ≤ 1) (hB : 1 ≤ B) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hε2 : ε ≤ (δ - δ') * (2 * B ^ 2)⁻¹) (hS : (∑ j, (a j : ℂ) • (P₁ j * P₂ j)).PosDef) (hu : IsUnit K)
    (hK : ‖K‖ ≤ B) (hK' : ‖K⁻¹‖ ≤ B) (l : ((1 - δ' : ℝ) : ℂ) • (∑ j, (a j : ℂ) • (P₁ j * P₂ j)) ≤ K * Kᴴ)
    (u : K * Kᴴ ≤ ((1 + δ' : ℝ) : ℂ) • ∑ j, (a j : ℂ) • (P₁ j * P₂ j)) :
    ∃ Q₁ Q₂ : Fin (termNumber q n₀) → Op V q,
      (∀ j, ((corridorLow q n₀ (2 * B ^ 2) ε : ℝ) : ℂ) • (1 : Op V q) ≤ Q₁ j ∧ SupportedOn Z₁ (Q₁ j)) ∧
      (∀ j, ((corridorLow q n₀ (2 * B ^ 2) ε : ℝ) : ℂ) • (1 : Op V q) ≤ Q₂ j ∧ SupportedOn Z₂ (Q₂ j)) ∧
      IsReference K (∑ j, Q₁ j * Q₂ j) δ B := by
  haveI : Nonempty (Fin n) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h8 := hS.diag_pos (i := fun _ => 0)
    rw [sum_of_isEmpty] at h8
    exact lt_irrefl _ h8
  obtain ⟨b₁, -⟩ := reference_bounds hS.posSemidef hδ' hB hu hK hK' l u
  obtain ⟨Q₁, Q₂, h₃, h₄, h₅, h₆⟩ := exists_corridor_terms h₁ h₂ hd hZ ha b₁ hε hε1
  exact ⟨Q₁, Q₂, h₃, h₄,
    isReference_of_change hS.posSemidef h0 hδ' h hδ1 hB hu hK hK' l u hε.le hε1 hε2 h₅ h₆⟩

/-- The insertion of an inside depends only on the inside, on the regions and on the operation at the cut. -/
theorem fresh_transfer {I J : Type*} [Fintype I] [Fintype J] {Λ Λ' : ℝ} {n n' : ℕ} {P : CutPass V q I δ Λ n}
    {P' : CutPass V q J δ' Λ' n'} {i : I} {j : J} {U R : Finset V} (h : P.Fresh i U R η)
    (hR : P'.Rin j = P.Rin i) (hN : P'.N j = P.N i) (hz : P'.zone j = P.zone i) (hT : P'.T j = P.T i) :
    P'.Fresh j U R η := by
  obtain ⟨t, m, H, ε, h₁, h₂, h₃⟩ := h
  exact ⟨t, m, H, ε, h₁, by rw [hR]; exact h₂, by rw [hN, hz, hT]; exact h₃⟩

end References

/-! ### The first pass for given operations -/

section First
open OrientedBase Schedule MeshData DiskData DiskLinked UniformLocality

section Pass
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {b : ℝ}

/-- The outside weight of the opened disk at `v` with the configuration `c`. -/
def diskWeight (t : SeamScales A) (H : Interaction L q ρ₀ b) (v : Vtx A.n) (c : Cfg (A.dsk v) q) :
    Op (Site L) q :=
  Transport.ptrace (A.dsk v).used ((t.M H v c)ᴴ * t.M H v c * (A.dg H v * (A.dg H v)ᴴ))

/-- **The operations at all disks.** The gates `T v`, `K v` and the replacements `c v j` with the weights
`w v j` have the properties of the first pass for the Hamiltonian `H`. The fields have norm at most `cap`. -/
structure DiskOps (t : SeamScales A) (H : Interaction L q ρ₀ b) (N : ℕ) (δ Λ cap : ℝ) where
  T : Vtx A.n → Gate (Site L) q
  K : Vtx A.n → Gate (Site L) q
  w : Vtx A.n → Fin N → ℝ
  c : ∀ v, Fin N → Cfg (A.dsk v) q
  supp_T : ∀ v, (T v).supp ⊆ A.bandW v
  supp_K : ∀ v, (K v).supp ⊆ A.bandW v
  w_nonneg : ∀ v j, 0 ≤ w v j
  norm_le : ∀ v j i, ‖(c v j).P i‖ ≤ cap
  linked : ∀ v, (T v).op * (A.dRO H * cprod univ (A.dRin H)) * (K v).op =
    A.dRO H * cprod univ (A.dRin H) * A.dg H v
  order_le : ∀ v, ((1 - δ : ℝ) : ℂ) • (∑ j, (w v j : ℂ) • diskWeight t H v (c v j)) ≤ (K v).op * (K v).opᴴ
  le_order : ∀ v, (K v).op * (K v).opᴴ ≤ ((1 + δ : ℝ) : ℂ) • ∑ j, (w v j : ℂ) • diskWeight t H v (c v j)
  transport : ∀ v, Moves (frame (A.du H) (fun v => (T v).op) (A.dRO H) (A.dRin H)) (A.bandW v)
    (thicken (A.bandW v) G.zw) Λ

variable {t : SeamScales A} {H : Interaction L q ρ₀ b} {N : ℕ} {δ Λ cap : ℝ}
  (hD : 32 * (769 * G.M ^ 2 * G.s) ≤ A.D)

include hD in
/-- The weight of a replacement acts outside of the disk. -/
theorem supportedOn_diskWeight (t : SeamScales A) (H : Interaction L q ρ₀ b) (v : Vtx A.n)
    (c : Cfg (A.dsk v) q) : SupportedOn (A.bandW v \ (A.dsk v).disk) (diskWeight t H v c) :=
  supportedOn_weight (t.supportedOn_M H v _)
    ((G.tiltRule.supportedOn_ratio_cut (G.ops H) (A.dcut v)).1.mono ((A.diskCuts hD H).zone_right v))
    (A.bandW_inter_disk_subset_used v)

/-- The cuts at all disks with given operations. -/
def DiskOps.pass (F : DiskOps t H N δ Λ cap) : CutPass (Site L) q (Vtx A.n) δ Λ 1 where
  A := G.tiltAmp H
  N := fun v => (A.dsk v).disk
  zone := A.bandW
  cone := fun v => thicken (A.bandW v) G.zw
  u := A.du H
  g := A.dg H
  T := fun v => (F.T v).op
  K := fun v => (F.K v).op
  S := fun v => ∑ j, (F.w v j : ℂ) • diskWeight t H v (F.c v j)
  RO := A.dRO H
  Rin := A.dRin H
  color := fun _ => 0
  disjoint := fun _ _ h => disjoint_bandW h
  zone_subset := (disk_cones (zw_le_of_margin hD) A.bandW_subset_vtxBall).1
  cone_disjoint := fun v v' h _ => (disk_cones (zw_le_of_margin hD) A.bandW_subset_vtxBall).2.1 v v' h
  supp_u := fun v => ((A.diskCuts hD H).cut v).supp_ratio.1
  unitary_u := fun v => (disk_ratios H v).2.1
  supp_g := fun v =>
    (G.tiltRule.supportedOn_ratio_cut (G.ops H) (A.dcut v)).1.mono ((A.diskCuts hD H).zone_right v)
  isUnit_g := fun v => (disk_ratios H v).2.2.2
  supp_T := fun v => (F.T v).supp_op.mono (F.supp_T v)
  isUnit_T := fun v => LinkedCutAux.isUnit_op (F.T v)
  supp_K := fun v => (F.K v).supp_op.mono (F.supp_K v)
  supp_S := fun v => SupportedOn.sum fun j _ => (supportedOn_diskWeight hD t H v _).smul _
  supp_RO := fun v => by rw [← diskCuts_RO hD H]; exact (A.diskCuts hD H).supp_RO v
  isUnit_RO := MeshAmplitude.isUnit_amp (MeshAmplitude.stepRule_isUnitary G q) _ _
  supp_Rin := fun v => by rw [← diskCuts_Rin hD H]; exact (A.diskCuts hD H).supp_Rin v
  isUnit_Rin := fun v => MeshAmplitude.isUnit_amp (MeshAmplitude.stepRule_isUnitary G q) _ _
  cut := by
    have h := (A.diskCuts hD H).exact (MeshAmplitude.stepRule_isUnitary G q)
    rwa [diskCuts_RO, diskCuts_Rin] at h
  linked := F.linked
  order_le := F.order_le
  le_order := F.le_order
  transport := F.transport

/-- The bounds of the pass from the bounds of the gates `K v` and from the references. -/
theorem DiskOps.passBounds (F : DiskOps t H N δ Λ cap) {B B' : ℝ} (hB : 1 ≤ B) (h₁ : ∀ v, ‖(F.K v).op‖ ≤ B)
    (h₂ : ∀ v, ‖(F.K v).op⁻¹‖ ≤ B)
    (h : ∀ v, IsReference (F.K v).op (∑ j, (F.w v j : ℂ) • diskWeight t H v (F.c v j)) δ B)
    (hB' : 2 * B ^ 2 + 1 ≤ B') : PassBounds (F.pass hD) B' := by
  have k₀ : ∀ v, IsUnit ((F.pass hD).K v) := fun v => LinkedCutAux.isUnit_op (F.K v)
  have k₁ : ∀ v, ‖(F.pass hD).K v‖ ≤ B := h₁
  have k₂ : ∀ v, ‖((F.pass hD).K v)⁻¹‖ ≤ B := h₂
  have k₃ : ∀ v, IsReference ((F.pass hD).K v) ((F.pass hD).S v) δ B := h
  exact passBounds_of hB k₀ k₁ k₂ k₃ hB'

/-- **The first pass with given operations.** The replacements of every disk have the numbers `Fin N`. -/
def DiskOps.diskPass (F : DiskOps t H N δ Λ cap) {η : ℝ} {ρ : ℕ} (hρ : 10 * A.m ≤ ρ)
    (fresh : ∀ v, (F.pass hD).Fresh v (A.dsk v).used {(A.dsk v).c} η) : DiskPass q A.sq δ Λ 1 η ρ :=
  { F.pass hD with
    used := fun v => (A.dsk v).used
    x₀ := fun v => (A.dsk v).c
    Ξ := fun _ => Fin N
    a := F.w
    M := fun v j => t.M H v (F.c v j)
    a_nonneg := F.w_nonneg
    supp_M := fun v _ => t.supportedOn_M H v _
    zone_inter_subset := A.bandW_inter_disk_subset_used
    S_eq := fun _ => rfl
    fresh := fresh
    squares := fun _ _ hx => sq_mem_around_of_mem_bandW hx
    diam_cone := fun v => ((disk_cones (zw_le_of_margin hD) A.bandW_subset_vtxBall).2.2.1 v).mono (by omega) }

/-- The geometry of the pass does not depend on the Hamiltonian and on the operations. -/
theorem DiskOps.diskPass_geometry (F : DiskOps t H N δ Λ cap) {η : ℝ} {ρ : ℕ} (hρ : 10 * A.m ≤ ρ)
    (fresh : ∀ v, (F.pass hD).Fresh v (A.dsk v).used {(A.dsk v).c} η) :
    (F.diskPass hD hρ fresh).N = (fun v => (A.dsk v).disk) ∧ (F.diskPass hD hρ fresh).zone = A.bandW ∧
      (F.diskPass hD hρ fresh).cone = (fun v => thicken (A.bandW v) G.zw) ∧
        (F.diskPass hD hρ fresh).color = (fun _ => 0) ∧
          (F.diskPass hD hρ fresh).used = (fun v => (A.dsk v).used) ∧
            (F.diskPass hD hρ fresh).x₀ = fun v => (A.dsk v).c := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The first pass has the properties that the second pass uses. -/
theorem DiskOps.isFirstPass (F : DiskOps t H N δ Λ cap) {η : ℝ} {ρ : ℕ} (hρ : 10 * A.m ≤ ρ)
    (fresh : ∀ v, (F.pass hD).Fresh v (A.dsk v).used {(A.dsk v).c} η) :
    IsFirstPass t H cap (F.diskPass hD hρ fresh) F.c :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, F.norm_le⟩

end Pass

/-! ### The first pass with uniform bounds and local data -/

/-- **The operations at one disk**, with explicit bounds. The number `lo` bounds the weight of every
replacement from below. -/
theorem exists_disk_data_sized (ρ₀ q : ℕ) [NeZero q] (Cs p : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ (κ C₀ C' : ℝ), 1 ≤ κ ∧ 1 ≤ C₀ ∧ 0 ≤ C' ∧ ∀ (m : ℕ) (b : ℝ), 0 ≤ b → ∃ lo : ℝ, 0 < lo ∧
      lo⁻¹ ≤ Real.exp (C' * ((1 + b) * ((m : ℝ) + 1) ^ 2)) ∧
      ∀ {L : ℕ} [NeZero L] (H : Interaction L q ρ₀ b) {G : Scales L ρ₀} {A : MeshData G} (t : SeamScales A),
        A.m ≤ m → G.M = 10000 → C₀ * (1 + b) ≤ Real.log G.s → ∀ hD : A.DiskScale, t.OrderScales 1 b Cs →
          RingComparison A H p (δ / (8 * 10 ^ 4)) → ∀ v : Vtx A.n, ∃ (T D K : Gate (Site L) q)
            (w : Fin (termNumber q (m ^ 2)) → ℝ) (c : Fin (termNumber q (m ^ 2)) → Cfg (A.dsk v) q),
            (A.diskCut hD.reach_le H v).Linked T D K (Real.exp (-(G.s / 2))) (κ * (1 + b) * A.r) ∧
            T.CostLE (κ * (1 + b) * (A.r * A.D)) ∧ (∀ j, 0 ≤ w j) ∧
            (∀ j i, ‖(c j).P i‖ ≤ (A.r : ℝ) ^ p) ∧
            (∀ j, (lo : ℂ) • (1 : Op (Site L) q) ≤ (w j : ℂ) • diskWeight t H v (c j)) ∧
            IsReference K.op (∑ j, (w j : ℂ) • diskWeight t H v (c j)) δ
              (2 * Real.exp (κ * (1 + b) * m)) := by
  obtain ⟨C₁, κ, hC₁, hκ, h₁⟩ := exists_disk_linked ρ₀ 10000
  obtain ⟨κ₃, hκ₃, h₃⟩ := exists_order_disk ρ₀ 10000
  obtain ⟨C₃, hC₃, h₃⟩ := h₃ (δ := δ / 4) (by positivity) (by linarith)
  obtain ⟨C₅, κg, hC₅, hκg, h₅⟩ := exists_tameList_disk ρ₀ 10000
  obtain ⟨C₆, hC₆, h₆⟩ := exists_openedRegular ρ₀ q Cs p
  obtain ⟨C₉, hC₉, h₉⟩ := FirstPass.numbers (δ := δ / (8 * 10 ^ 4)) (by positivity) hκ₃ p
  refine ⟨κ, C₁ + C₃ + C₅ + C₆ + C₉ + 100, 2 / δ + (8 + 2 * κ) + 2 * q + 2 + 4 * κg, hκ, by linarith,
    by positivity, fun m b hb => ?_⟩
  -- the bounds
  set BK : ℝ := 2 * Real.exp (κ * (1 + b) * m) with hBK
  set cg : ℝ := Real.exp (κg * (1 + b) * m) with hcg
  have hm₀ : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hBK1 : 1 ≤ BK := by
    have : 1 ≤ Real.exp (κ * (1 + b) * m) := Real.one_le_exp (by positivity)
    linarith
  have hcg1 : 1 ≤ cg := Real.one_le_exp (by positivity)
  refine ⟨diskLow q (m ^ 2) δ BK cg, diskLow_pos hδ hBK1 hcg1, inv_diskLow_le (sq_le_unit hb).1 hδ
    (by linarith) (by linarith) (two_mul_sq_exp_le (by linarith) hb) (exp_cost_le (by linarith) hb), ?_⟩
  intro L _ H G A t hAm hM hs hD ht hcomp v
  have ht₁ := ht.tight.h₀_le
  have ht₂ := ht.tight.le_kw
  have use : ∀ {C : ℝ}, C ≤ C₁ + C₃ + C₅ + C₆ + C₉ + 100 → C * (1 + b) ≤ Real.log G.s := fun h =>
    (mul_le_mul_of_nonneg_right h (by linarith)).trans hs
  have hs₀ : (0 : ℝ) < G.s := Nat.cast_pos.mpr G.s_pos
  have hD₀ := hD.reach_le
  have h₀ := A.toDiskLengths.scales
  have h₀' := A.sizes
  have hsr : (G.s : ℝ) ≤ A.r := by
    have h1 := hD.radius_ge
    have h2 : G.s * 1 ≤ G.s * A.D := Nat.mul_le_mul_left _ (by have := A.band_lengths; omega)
    exact_mod_cast (by omega : G.s ≤ A.r)
  have n₁ := ht.pitch
  obtain ⟨n₂, n₃, n₄, n₆, -⟩ := h₉ (y := 1 + b) (s := G.s) (r := A.r) (m := A.m) (D := A.D)
    (by linarith) (use (by linarith)) hs₀ hsr (by exact_mod_cast (by omega : A.r ≤ A.m))
    (by exact_mod_cast hD.margin_ge) n₁
  have hr1 : (1 : ℝ) ≤ A.r := by exact_mod_cast (by omega : 1 ≤ A.r)
  have hrm : (A.r : ℝ) ≤ A.m := by exact_mod_cast (by omega : A.r ≤ A.m)
  have hrm' : (A.r : ℝ) ≤ m := by exact_mod_cast (by omega : A.r ≤ m)
  -- the distance of the ring from the boundary
  have hsD : 10 ^ 6 * 10000 ^ 2 * G.s ≤ A.D := by
    have h1 := G.hs
    have h2 : 1000 ≤ G.s := by omega
    calc 10 ^ 6 * 10000 ^ 2 * G.s ≤ 1000 ^ 5 * G.s := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ G.s ^ 5 * G.s := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h2 5)
      _ = G.s ^ 6 := (pow_succ _ _).symm
      _ ≤ A.D := hD.margin_ge
  -- Proposition 10
  obtain ⟨T, D, K, hT, hTc⟩ := h₁ H A hD hM (use (by linarith))
  -- the relative order
  have hlogr : Real.log A.r ≤ (G.s : ℝ) ^ (1 / 8 : ℝ) :=
    (Real.log_le_log (by linarith) hrm).trans n₁
  have hcomp' : PressureComparison ((A.dsk v).disk \ (A.dsk v).deep) ((A.dsk v).diskHam H)
      (fun ξ : (A.dsk v).Repl q ((A.r : ℝ) ^ p) => (A.dsk v).openedHam H ξ.1.1 ξ.1.2)
      (2 * (κ₃ * (1 + b) * A.r)) (δ / (8 * 10 ^ 4)) := by
    refine (hcomp v).mono Subset.rfl ?_ le_rfl
    calc 2 * (κ₃ * (1 + b) * A.r) = 2 * (κ₃ * (1 + b)) * A.r := by ring
      _ ≤ A.r * A.r := mul_le_mul_of_nonneg_right (n₆.trans hsr) (by linarith)
      _ = (A.r : ℝ) ^ 2 := (pow_two _).symm
  obtain ⟨n, a, ξ, ha₀, hord⟩ := h₃ H (A.dsk v) hM (use (by linarith)) hsD
    hlogr (isBoundaryCut_dcut A v) (cap := (A.r : ℝ) ^ (p)) n₂
    (ε := Real.exp (-(G.s : ℝ))) (n₃.trans (by linarith)) (c₀ := δ / (8 * 10 ^ 4)) (by linarith)
    (Mo := fun ξ => t.M H v (ofRepl A v ξ))
    (fun ξ => h₆ H t ht₁ ht₂ hM (use (by linarith)) n₁ v (ofRepl A v ξ) fun i =>
      (ξ.2 i).2.2.trans (pow_le_pow_left₀ (by linarith) hrm _))
    (fun ξ => t.supportedOn_M H v _) hcomp'
  have hord' : RelOrder (δ / 4) (∑ j, (a j : ℂ) • diskWeight t H v (ofRepl A v (ξ j)))
    (cutWeight (A.dsk v).disk (G.cutGate H (A.dcut v)) ((A.dsk v).diskAmp H)) := hord
  -- the weights of the single replacements
  have hcard : #(A.bandW v \ (A.dsk v).disk) ≤ m ^ 2 :=
    (card_le_card (sdiff_subset.trans (A.bandW_subset_vtxBall v))).trans
      ((A.card_vtxBall_le v _).trans (Nat.pow_le_pow_left (by omega) 2))
  have hgb : IsUnit (A.dg H v) ∧ ‖A.dg H v‖ ≤ cg ∧ ‖(A.dg H v)⁻¹‖ ≤ cg := by
    obtain ⟨-, -, -, h8, -, -⟩ := h₅ H (A.dsk v) hM (use (by linarith)) hsD (isBoundaryCut_dcut A v)
    have h9 : Real.exp (κg * (1 + b) * A.r) ≤ cg :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrm' (by positivity))
    have h10 : A.dg H v = (G.cutGate H (A.dcut v)).op := rfl
    rw [h10, LinkedCutAux.inv_op_eq]
    exact ⟨LinkedCutAux.isUnit_op _, h8.1.trans h9, h8.2.trans h9⟩
  have hWb : ∀ j, ∃ τ : ℝ, 0 < τ ∧ (((cg ^ 2)⁻¹ * τ : ℝ) : ℂ) • (1 : Op (Site L) q) ≤
      diskWeight t H v (ofRepl A v (ξ j)) ∧
        diskWeight t H v (ofRepl A v (ξ j)) ≤ ((cg ^ 2 * τ : ℝ) : ℂ) • (1 : Op (Site L) q) := fun j =>
    exists_weight_bounds (t.supportedOn_M H v _) (SeamScales.isUnit_part t H _ _ _) hgb.1 hcg1 hgb.2.1 hgb.2.2
  -- the matrix `K`
  have hKb : ‖(K v).op‖ ≤ BK ∧ ‖(K v).op⁻¹‖ ≤ BK := by
    have h9 : 2 * Real.exp (κ * (1 + b) * A.r) ≤ BK :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrm' (by positivity)))
        zero_le_two
    rw [LinkedCutAux.inv_op_eq]
    exact ⟨(hT v).norm_κ.trans h9, (hT v).norm_κ_inv.trans h9⟩
  have h7 := (hT v).order_ge
  have h8 := (hT v).order_le
  rw [diskCut_Q hD₀ H v] at h7 h8
  have hS' := hord'.posDef.posSemidef
  obtain ⟨h9, h10⟩ := hord'.comp (by linarith) (by linarith) (Real.exp_nonneg _) (n₄.trans (by linarith))
    h7 h8
  obtain ⟨i, w, hw, hwlo, href⟩ := exists_disk_reference
    (fun j => supportedOn_diskWeight hD₀ t H v (ofRepl A v (ξ j))) hcard ha₀ hδ hδ1 hBK1 hcg1 hWb
    hord'.posDef (LinkedCutAux.isUnit_op (K v)) hKb.1 hKb.2
    ((OrderOnSpins.smul_mono_left hS' (by linarith)).trans h9)
    (h10.trans (OrderOnSpins.smul_mono_left hS' (by linarith)))
  exact ⟨T v, D v, K v, w, fun j => ofRepl A v (ξ (i j)), hT v, hTc v, hw,
    fun j k => ((ξ (i j)).2 k).2.2, hwlo, href⟩

/-- **The operations at one disk**, with uniform bounds. The number `lo` bounds the weight of every
replacement from below. It depends only on the pitch `m`, on `b` and on the range. -/
theorem exists_disk_data (ρ₀ q : ℕ) [NeZero q] (Cs p : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ (κ C₀ : ℝ), 1 ≤ κ ∧ 1 ≤ C₀ ∧ ∀ (m : ℕ) (b : ℝ), 0 ≤ b → ∃ lo : ℝ, 0 < lo ∧
      ∀ {L : ℕ} [NeZero L] (H : Interaction L q ρ₀ b) {G : Scales L ρ₀} {A : MeshData G} (t : SeamScales A),
        A.m ≤ m → G.M = 10000 → C₀ * (1 + b) ≤ Real.log G.s → ∀ hD : A.DiskScale, t.OrderScales 1 b Cs →
          RingComparison A H p (δ / (8 * 10 ^ 4)) → ∀ v : Vtx A.n, ∃ (T D K : Gate (Site L) q)
            (w : Fin (termNumber q (m ^ 2)) → ℝ) (c : Fin (termNumber q (m ^ 2)) → Cfg (A.dsk v) q),
            (A.diskCut hD.reach_le H v).Linked T D K (Real.exp (-(G.s / 2))) (κ * (1 + b) * A.r) ∧
            T.CostLE (κ * (1 + b) * (A.r * A.D)) ∧ (∀ j, 0 ≤ w j) ∧
            (∀ j i, ‖(c j).P i‖ ≤ (A.r : ℝ) ^ p) ∧
            (∀ j, (lo : ℂ) • (1 : Op (Site L) q) ≤ (w j : ℂ) • diskWeight t H v (c j)) ∧
            IsReference K.op (∑ j, (w j : ℂ) • diskWeight t H v (c j)) δ
              (2 * Real.exp (κ * (1 + b) * m)) := by
  obtain ⟨κ, C₀, C', h₁, h₂, -, h⟩ := exists_disk_data_sized ρ₀ q Cs p hδ hδ1
  refine ⟨κ, C₀, h₁, h₂, fun m b hb => ?_⟩
  obtain ⟨lo, hlo, -, h⟩ := h m b hb
  exact ⟨lo, hlo, h⟩

section Family
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {b : ℝ}

/-- **The restriction of the Hamiltonian to the neighborhood of a junction.** The matrices of the first pass
at `v` are chosen for this Hamiltonian. -/
def nearJunction (H : Interaction L q ρ₀ b) (v : Vtx A.n) : Interaction L q ρ₀ b :=
  H.only fun Z => Z ⊆ A.vtxBall v (2 * A.r)

theorem nearJunction_congr {H H' : Interaction L q ρ₀ b} {v : Vtx A.n}
    (h : ∀ Z ⊆ A.vtxBall v (2 * A.r), H.term Z = H'.term Z) :
    nearJunction (A := A) H v = nearJunction H' v := only_congr h

/-- The disk and the zone of its cut lie in the neighborhood of the junction. -/
theorem disk_subset_ball (v : Vtx A.n) : A.bandW v ∪ (A.dsk v).disk ⊆ A.vtxBall v (2 * A.r) := by
  have h₀ := A.toDiskLengths.scales
  exact union_subset ((A.bandW_subset_vtxBall v).trans (vtxBall_mono (by omega)))
    fun x hx => mem_vtxBall.mpr (rho_le_of_mem hx)

/-- The restriction has the same terms near the disk. -/
theorem nearJunction_term (H : Interaction L q ρ₀ b) (v : Vtx A.n) :
    ∀ Z ⊆ A.bandW v ∪ (A.dsk v).disk, H.term Z = (nearJunction (A := A) H v).term Z := fun _ hZ =>
  (Interaction.only_term_of_pos (H := H) (A := fun Z => Z ⊆ A.vtxBall v (2 * A.r))
    (hZ.trans (disk_subset_ball v))).symm

theorem diskWeight_terms {H H' : Interaction L q ρ₀ b} {v : Vtx A.n} (hD : 32 * (769 * G.M ^ 2 * G.s) ≤ A.D)
    (h : ∀ Z ⊆ A.bandW v ∪ (A.dsk v).disk, H'.term Z = H.term Z) (t : SeamScales A) (c : Cfg (A.dsk v) q) :
    diskWeight t H' v c = diskWeight t H v c := by
  rw [diskWeight, diskWeight, M_terms h, (du_dg_terms h hD).2]

end Family

/-- **The first pass for all Hamiltonians on one mesh, with explicit bounds and local data.** The gates, the
weights and the replacements at the junction `v` depend only on the terms within distance `2 r` of `v`. The
logarithms of the number of replacements and of all bounds are at most a multiple of `(1 + b) (m + 1)²`. -/
theorem exists_uniformFirstPass_sized (ρ₀ q : ℕ) [NeZero q] (hq : 2 ≤ q) (Cs p : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) : ∃ C₀ C' : ℝ, 1 ≤ C₀ ∧ 0 ≤ C' ∧ ∀ (m : ℕ) (b : ℝ), 0 ≤ b → ∃ (N : ℕ) (B : ℝ),
      ((N : ℝ) ≤ Real.exp (C' * ((1 + b) * ((m : ℝ) + 1) ^ 2)) ∧
        B ≤ Real.exp (C' * ((1 + b) * ((m : ℝ) + 1) ^ 2))) ∧ 0 < N ∧ 1 ≤ B ∧
      ∀ {L : ℕ} [NeZero L] {G : Scales L ρ₀} {A : MeshData G} (t : SeamScales A), A.m ≤ m → G.M = 10000 →
        C₀ * (1 + b) ≤ Real.log G.s → ∀ hD : A.DiskScale, t.OrderScales 1 b Cs →
          (∀ H : Interaction L q ρ₀ b, RingComparison A H p (δ / (8 * 10 ^ 4))) →
            ∀ {Λ : ℝ}, (A.m : ℝ) ^ 3 ≤ Λ →
              ∃ F : ∀ H : Interaction L q ρ₀ b, DiskOps t H N δ Λ ((A.r : ℝ) ^ p),
                (∀ H v, ((F H).pass hD.reach_le).Fresh v (A.dsk v).used {(A.dsk v).c}
                  (Real.exp (-(G.s : ℝ) ^ (1 / 8 : ℝ)))) ∧
                (∀ H, PassBounds ((F H).pass hD.reach_le) B) ∧
                (∀ H v j, ((B⁻¹ : ℝ) : ℂ) • (1 : Op (Site L) q) ≤
                  ((F H).w v j : ℂ) • diskWeight t H v ((F H).c v j)) ∧
                ∀ H H' v, (∀ Z ⊆ A.vtxBall v (2 * A.r), H.term Z = H'.term Z) →
                  (F H).T v = (F H').T v ∧ (F H).K v = (F H').K v ∧ (F H).w v = (F H').w v ∧
                    (F H).c v = (F H').c v := by
  obtain ⟨κ, C₁, C', hκ, hC₁, hC', h₁⟩ := exists_disk_data_sized ρ₀ q Cs p hδ hδ1
  obtain ⟨C₂, hC₂, h₂⟩ := exists_disk_fresh ρ₀ 10000 q hq hκ
  obtain ⟨C₄, hC₄, h₄⟩ := exists_disk_transport_pow ρ₀ 10000 (zero_le_one.trans hκ)
  obtain ⟨C₉, hC₉, h₉⟩ := FirstPass.numbers (δ := 1) one_pos (zero_le_one.trans hκ) p
  have hq₀ : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  refine ⟨C₁ + C₂ + C₄ + C₉ + 100, 8 + 2 * κ + C' + 2 + (2 * q + 2), by linarith, by linarith,
    fun m b hb => ?_⟩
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
    Nat.succ_pos _, by nlinarith, ?_⟩
  intro L _ G A t hAm hM hs hD ht hcomp Λ hΛ
  have use : ∀ {C : ℝ}, C ≤ C₁ + C₂ + C₄ + C₉ + 100 → C * (1 + b) ≤ Real.log G.s := fun h =>
    (mul_le_mul_of_nonneg_right h (by linarith)).trans hs
  have hs₀ : (0 : ℝ) < G.s := Nat.cast_pos.mpr G.s_pos
  have hD₀ := hD.reach_le
  have hzw : G.zw ≤ A.D := zw_le_of_margin hD₀
  have h₀ := A.toDiskLengths.scales
  have h₀' := A.sizes
  have hs1 : (1 : ℝ) ≤ G.s := by exact_mod_cast G.s_pos
  have hrm' : (A.r : ℝ) ≤ m := by exact_mod_cast (by omega : A.r ≤ m)
  have hsr : (G.s : ℝ) ≤ A.r := by
    have h1 := hD.radius_ge
    have h2 : G.s * 1 ≤ G.s * A.D := Nat.mul_le_mul_left _ (by have := A.band_lengths; omega)
    exact_mod_cast (by omega : G.s ≤ A.r)
  obtain ⟨-, -, -, -, n₇⟩ := h₉ (y := 1 + b) (s := G.s) (r := A.r) (m := A.m) (D := A.D)
    (by linarith) (use (by linarith)) hs₀ hsr (by exact_mod_cast (by omega : A.r ≤ A.m))
    (by exact_mod_cast hD.margin_ge) ht.pitch
  -- the data for the restricted Hamiltonians
  choose T D K w c hT hTc hw hc hwlo href using fun (H : Interaction L q ρ₀ b) =>
    h₁ H t hAm hM (use (by linarith)) hD ht (hcomp H)
  have hsT : ∀ H v, (T H v).supp ⊆ A.bandW v := fun H v => (hT H v).supp_T.subset
  have hsK : ∀ H v, (K H v).supp ⊆ A.bandW v := fun H v => (hT H v).supp_κ.subset
  have hW : ∀ (H : Interaction L q ρ₀ b) (v : Vtx A.n) (c : Cfg (A.dsk v) q),
      diskWeight t H v c = diskWeight t (nearJunction (A := A) H v) v c := fun H v c =>
    diskWeight_terms hD₀ (nearJunction_term H v) t c
  let F : ∀ H : Interaction L q ρ₀ b, DiskOps t H (termNumber q (m ^ 2)) δ Λ ((A.r : ℝ) ^ p) := fun H =>
    { T := fun v => T (nearJunction (A := A) H v) v
      K := fun v => K (nearJunction (A := A) H v) v
      w := fun v => w (nearJunction (A := A) H v) v
      c := fun v => c (nearJunction (A := A) H v) v
      supp_T := fun v => hsT _ v
      supp_K := fun v => hsK _ v
      w_nonneg := fun v => hw _ v
      norm_le := fun v => hc _ v
      linked := fun v => disk_linked (nearJunction_term H v) hD₀ (hT (nearJunction (A := A) H v) v)
      order_le := fun v => by
        simp only [hW H v]; exact (href (nearJunction (A := A) H v) v).order_le
      le_order := fun v => by
        simp only [hW H v]; exact (href (nearJunction (A := A) H v) v).le_order
      transport := fun v => (h₄ hM (use (by linarith)) hzw A.bandW_subset_vtxBall
        (fun v => ((A.diskCuts hD₀ H).cut v).supp_ratio.1) (fun v => (disk_ratios H v).2.1)
        (T := fun v => T (nearJunction (A := A) H v) v) (fun v => hsT _ v)
        (fun v => hTc (nearJunction (A := A) H v) v) (dRO_mul_dRin A H) v).mono Subset.rfl Subset.rfl hΛ }
  have hhalf : Real.exp (-(G.s : ℝ) ^ (1 / 8 : ℝ)) ≤ 1 / 2 := by
    have h8 : (1 : ℝ) ≤ (G.s : ℝ) ^ (1 / 8 : ℝ) := Real.one_le_rpow hs1 (by norm_num)
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have := Real.add_one_le_exp ((G.s : ℝ) ^ (1 / 8 : ℝ))
    linarith
  have hKb : ∀ H v, ‖(K H v).op‖ ≤ BK ∧ ‖(K H v).op⁻¹‖ ≤ BK := fun H v => by
    have h9 : 2 * Real.exp (κ * (1 + b) * A.r) ≤ BK :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrm' (by positivity)))
        zero_le_two
    rw [LinkedCutAux.inv_op_eq]
    exact ⟨(hT H v).norm_κ.trans h9, (hT H v).norm_κ_inv.trans h9⟩
  refine ⟨F, fun H v => ?_, fun H => ?_, fun H v j => ?_, fun H H' v h => ?_⟩
  · exact (h₂ (nearJunction (A := A) H v) A hD hM (use (by linarith)) (hT (nearJunction (A := A) H v) v)
      (P := (F H).pass hD₀) rfl rfl rfl
      ((dRin_terms (nearJunction_term H v)).trans (congrFun (diskCuts_Rin hD₀ _) v).symm)
      (singleton_subset_iff.mpr (mem_sdiff.mpr (A.dsk v).center_notMem_used))
      (card_singleton _).le).mono n₇ hhalf
  · refine (F H).passBounds hD₀ hBK1 (fun v => (hKb (nearJunction (A := A) H v) v).1)
      (fun v => (hKb (nearJunction (A := A) H v) v).2) (fun v => ?_) hBB
    simp only [hW H v]
    exact href (nearJunction (A := A) H v) v
  · rw [hW H v]
    exact (OrderOnSpins.smul_mono_left PosSemidef.one hloB).trans (hwlo (nearJunction (A := A) H v) v j)
  · have h' := nearJunction_congr h
    refine ⟨?_, ?_, ?_, ?_⟩
    · change T (nearJunction (A := A) H v) v = T (nearJunction (A := A) H' v) v
      rw [h']
    · change K (nearJunction (A := A) H v) v = K (nearJunction (A := A) H' v) v
      rw [h']
    · change w (nearJunction (A := A) H v) v = w (nearJunction (A := A) H' v) v
      rw [h']
    · change c (nearJunction (A := A) H v) v = c (nearJunction (A := A) H' v) v
      rw [h']

/-- **The first pass for all Hamiltonians on one mesh, with uniform bounds and local data.** The gates, the
weights and the replacements at the junction `v` depend only on the terms within distance `2 r` of `v`. All
bounds depend only on the pitch `m`, on `b` and on the range. -/
theorem exists_uniformFirstPass (ρ₀ q : ℕ) [NeZero q] (hq : 2 ≤ q) (Cs p : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ (m : ℕ) (b : ℝ), 0 ≤ b → ∃ (N : ℕ) (B : ℝ), 0 < N ∧ 1 ≤ B ∧
      ∀ {L : ℕ} [NeZero L] {G : Scales L ρ₀} {A : MeshData G} (t : SeamScales A), A.m ≤ m → G.M = 10000 →
        C₀ * (1 + b) ≤ Real.log G.s → ∀ hD : A.DiskScale, t.OrderScales 1 b Cs →
          (∀ H : Interaction L q ρ₀ b, RingComparison A H p (δ / (8 * 10 ^ 4))) →
            ∀ {Λ : ℝ}, (A.m : ℝ) ^ 3 ≤ Λ →
              ∃ F : ∀ H : Interaction L q ρ₀ b, DiskOps t H N δ Λ ((A.r : ℝ) ^ p),
                (∀ H v, ((F H).pass hD.reach_le).Fresh v (A.dsk v).used {(A.dsk v).c}
                  (Real.exp (-(G.s : ℝ) ^ (1 / 8 : ℝ)))) ∧
                (∀ H, PassBounds ((F H).pass hD.reach_le) B) ∧
                (∀ H v j, ((B⁻¹ : ℝ) : ℂ) • (1 : Op (Site L) q) ≤
                  ((F H).w v j : ℂ) • diskWeight t H v ((F H).c v j)) ∧
                ∀ H H' v, (∀ Z ⊆ A.vtxBall v (2 * A.r), H.term Z = H'.term Z) →
                  (F H).T v = (F H').T v ∧ (F H).K v = (F H').K v ∧ (F H).w v = (F H').w v ∧
                    (F H).c v = (F H').c v := by
  obtain ⟨C₀, C', h₁, -, h⟩ := exists_uniformFirstPass_sized ρ₀ q hq Cs p hδ hδ1
  refine ⟨C₀, h₁, fun m b hb => ?_⟩
  obtain ⟨N, B, -, h⟩ := h m b hb
  exact ⟨N, B, h⟩

end First

end LocalExpectations.UniformFirstPass
