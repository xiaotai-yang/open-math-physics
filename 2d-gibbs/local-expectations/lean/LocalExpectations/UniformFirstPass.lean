import GibbsDepth.FirstPass
import LocalExpectations.Passes
import LocalExpectations.UniformTerms

/-!
# The first pass with uniform bounds

`GibbsDepth.exists_firstPass` gives the cuts at all disks of the mesh. This file repeats its proof and keeps
the bounds that the labels of the measurement need. All of them depend only on the pitch `m`, on the bound `b`
of the interaction and on its range, and not on the size of the torus.
* The matrices `K v` and their inverses are bounded by Proposition 10 of the thermal decomposition.
* The reference `S v` is a positive combination of the outside weights of finitely many opened disks. These
  weights are comparable to multiples of the identity (`exists_weight_bounds`), because the ratio at the cut
  is bounded. So `exists_disk_reference` replaces the combination by one with a bounded number of terms that
  are all bounded below. The error increases from `δ / 2` to `δ`.

**Main results**
* `IsReference K S δ B`: the operator `S` agrees with `K K†` up to the relative error `δ`, with bounds that
  depend on `B`. `isReference_of_change`: this property is stable under small changes of `S`.
* `exists_disk_reference`, `exists_corridor_reference`: the new references of the two passes.
* `exists_uniformFirstPass`: the first pass with uniform bounds.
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

/-! ### The first pass -/

section First
open OrientedBase Schedule MeshData DiskData DiskLinked

/-- **The first pass with uniform bounds.** All bounds depend only on the pitch `m`, on `b` and on the range,
and not on the size of the torus. -/
theorem exists_uniformFirstPass (ρ₀ q : ℕ) [NeZero q] (hq : 2 ≤ q) (Cs p : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ (m : ℕ) (b : ℝ), 0 ≤ b → ∃ (N₁ : ℕ) (B : ℝ), 1 ≤ B ∧
      ∀ {L : ℕ} [NeZero L] (H : Interaction L q ρ₀ b) {G : Scales L ρ₀} {A : MeshData G} (t : SeamScales A),
        A.m ≤ m → G.M = 10000 → C₀ * (1 + b) ≤ Real.log G.s → A.DiskScale → t.OrderScales 1 b Cs →
          RingComparison A H p (δ / (8 * 10 ^ 4)) → ∀ {Λ : ℝ}, (A.m : ℝ) ^ 3 ≤ Λ → ∀ ρ : ℕ, 10 * A.m ≤ ρ →
            ∃ (D : DiskPass q A.sq δ Λ 1 (Real.exp (-(G.s : ℝ) ^ (1 / 8 : ℝ))) ρ)
              (cfg : ∀ v, D.Ξ v → Cfg (A.dsk v) q), IsFirstPass t H ((A.r : ℝ) ^ p) D cfg ∧
                PassBounds D.toCutPass B ∧ (∀ v, Nonempty (D.Ξ v)) ∧ (∀ v, Fintype.card (D.Ξ v) ≤ N₁) ∧
                ∀ v ξ, ((B⁻¹ : ℝ) : ℂ) • (1 : Op (Site L) q) ≤ diskTerm D v ξ := by
  obtain ⟨C₁, κ, hC₁, hκ, h₁⟩ := exists_disk_linked ρ₀ 10000
  obtain ⟨C₂, hC₂, h₂⟩ := exists_disk_fresh ρ₀ 10000 q hq hκ
  obtain ⟨κ₃, hκ₃, h₃⟩ := exists_order_disk ρ₀ 10000
  obtain ⟨C₃, hC₃, h₃⟩ := h₃ (δ := δ / 4) (by positivity) (by linarith)
  obtain ⟨C₄, hC₄, h₄⟩ := exists_disk_transport_pow ρ₀ 10000 (zero_le_one.trans hκ)
  obtain ⟨C₅, κg, hC₅, hκg, h₅⟩ := exists_tameList_disk ρ₀ 10000
  obtain ⟨C₆, hC₆, h₆⟩ := exists_openedRegular ρ₀ q Cs p
  obtain ⟨C₉, hC₉, h₉⟩ := FirstPass.numbers (δ := δ / (8 * 10 ^ 4)) (by positivity) hκ₃ p
  refine ⟨C₁ + C₂ + C₃ + C₄ + C₅ + C₆ + C₉ + 100, by linarith, fun m b hb => ?_⟩
  -- the bounds
  set BK : ℝ := 2 * Real.exp (κ * (1 + b) * m) with hBK
  set cg : ℝ := Real.exp (κg * (1 + b) * m) with hcg
  have hm₀ : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hBK1 : 1 ≤ BK := by
    have : 1 ≤ Real.exp (κ * (1 + b) * m) := Real.one_le_exp (by positivity)
    linarith
  have hcg1 : 1 ≤ cg := Real.one_le_exp (by positivity)
  have hlo := diskLow_pos (q := q) (n₀ := m ^ 2) hδ hBK1 hcg1
  set lo : ℝ := diskLow q (m ^ 2) δ BK cg with hlodef
  refine ⟨termNumber q (m ^ 2), 2 * BK ^ 2 + 1 + lo⁻¹, ?_, ?_⟩
  · have : 0 < lo⁻¹ := by positivity
    nlinarith
  intro L _ H G A t hAm hM hs hD ht hcomp Λ hΛ ρ hρ
  have ht₁ := ht.tight.h₀_le
  have ht₂ := ht.tight.le_kw
  have use : ∀ {C : ℝ}, C ≤ C₁ + C₂ + C₃ + C₄ + C₅ + C₆ + C₉ + 100 → C * (1 + b) ≤ Real.log G.s := fun h =>
    (mul_le_mul_of_nonneg_right h (by linarith)).trans hs
  have hs₀ : (0 : ℝ) < G.s := Nat.cast_pos.mpr G.s_pos
  have hD₀ := hD.reach_le
  have hzw : G.zw ≤ A.D := zw_le_of_margin hD₀
  have h₀ := A.toDiskLengths.scales
  have h₀' := A.sizes
  have hsr : (G.s : ℝ) ≤ A.r := by
    have h1 := hD.radius_ge
    have h2 : G.s * 1 ≤ G.s * A.D := Nat.mul_le_mul_left _ (by have := A.band_lengths; omega)
    exact_mod_cast (by omega : G.s ≤ A.r)
  have n₁ := ht.pitch
  obtain ⟨n₂, n₃, n₄, n₆, n₇⟩ := h₉ (y := 1 + b) (s := G.s) (r := A.r) (m := A.m) (D := A.D)
    (by linarith) (use (by linarith)) hs₀ hsr (by exact_mod_cast (by omega : A.r ≤ A.m))
    (by exact_mod_cast hD.margin_ge) n₁
  have hr1 : (1 : ℝ) ≤ A.r := by exact_mod_cast (by omega : 1 ≤ A.r)
  have hs1 : (1 : ℝ) ≤ G.s := by exact_mod_cast G.s_pos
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
  obtain ⟨T, D, κ', hT, hTc⟩ := h₁ H A hD hM (use (by linarith))
  -- the relative order
  have hlogr : Real.log A.r ≤ (G.s : ℝ) ^ (1 / 8 : ℝ) :=
    (Real.log_le_log (by linarith) hrm).trans n₁
  have horder : ∀ v : Vtx A.n, ∃ (n : ℕ) (a : Fin n → ℝ)
      (ξ : Fin n → (A.dsk v).Repl q ((A.r : ℝ) ^ (p))), (∀ j, 0 ≤ a j) ∧
        RelOrder (δ / 4) (∑ j, (a j : ℂ) • Transport.ptrace (A.dsk v).used
          ((t.M H v (ofRepl A v (ξ j)))ᴴ * t.M H v (ofRepl A v (ξ j)) *
            ((G.cutGate H (A.dcut v)).op * (G.cutGate H (A.dcut v)).opᴴ)))
          (cutWeight (A.dsk v).disk (G.cutGate H (A.dcut v)) ((A.dsk v).diskAmp H)) := fun v => by
    have hcomp' : PressureComparison ((A.dsk v).disk \ (A.dsk v).deep) ((A.dsk v).diskHam H)
        (fun ξ : (A.dsk v).Repl q ((A.r : ℝ) ^ p) => (A.dsk v).openedHam H ξ.1.1 ξ.1.2)
        (2 * (κ₃ * (1 + b) * A.r)) (δ / (8 * 10 ^ 4)) := by
      refine (hcomp v).mono Subset.rfl ?_ le_rfl
      calc 2 * (κ₃ * (1 + b) * A.r) = 2 * (κ₃ * (1 + b)) * A.r := by ring
        _ ≤ A.r * A.r := mul_le_mul_of_nonneg_right (n₆.trans hsr) (by linarith)
        _ = (A.r : ℝ) ^ 2 := (pow_two _).symm
    exact h₃ H (A.dsk v) hM (use (by linarith)) hsD
      hlogr (isBoundaryCut_dcut A v) (cap := (A.r : ℝ) ^ (p)) n₂
      (ε := Real.exp (-(G.s : ℝ))) (n₃.trans (by linarith)) (c₀ := δ / (8 * 10 ^ 4)) (by linarith)
      (Mo := fun ξ => t.M H v (ofRepl A v ξ))
      (fun ξ => h₆ H t ht₁ ht₂ hM (use (by linarith)) n₁ v (ofRepl A v ξ) fun i =>
        (ξ.2 i).2.2.trans (pow_le_pow_left₀ (by linarith) hrm _))
      (fun ξ => t.supportedOn_M H v _) hcomp'
  choose n a ξ ha₀ hord using horder
  -- the weights of the single replacements
  set W : ∀ v, Fin (n v) → Op (Site L) q := fun v j => Transport.ptrace (A.dsk v).used
    ((t.M H v (ofRepl A v (ξ v j)))ᴴ * t.M H v (ofRepl A v (ξ v j)) * (A.dg H v * (A.dg H v)ᴴ)) with hWdef
  have hord' : ∀ v, RelOrder (δ / 4) (∑ j, (a v j : ℂ) • W v j)
    (cutWeight (A.dsk v).disk (G.cutGate H (A.dcut v)) ((A.dsk v).diskAmp H)) := hord
  set F := A.diskCuts hD₀ H with hF
  have hstep := MeshAmplitude.stepRule_isUnitary G q
  have hg : ∀ v, SupportedOn (A.bandW v) (A.dg H v) := fun v =>
    (G.tiltRule.supportedOn_ratio_cut (G.ops H) (A.dcut v)).1.mono (F.zone_right v)
  have hWs : ∀ v j, SupportedOn (A.bandW v \ (A.dsk v).disk) (W v j) := fun v j =>
    supportedOn_weight (t.supportedOn_M H v _) (hg v) (A.bandW_inter_disk_subset_used v)
  have hcard : ∀ v, #(A.bandW v \ (A.dsk v).disk) ≤ m ^ 2 := fun v => by
    refine (card_le_card (sdiff_subset.trans (A.bandW_subset_vtxBall v))).trans
      ((A.card_vtxBall_le v _).trans (Nat.pow_le_pow_left (by omega) 2))
  have hgb : ∀ v, IsUnit (A.dg H v) ∧ ‖A.dg H v‖ ≤ cg ∧ ‖(A.dg H v)⁻¹‖ ≤ cg := fun v => by
    obtain ⟨-, -, -, h8, -, -⟩ := h₅ H (A.dsk v) hM (use (by linarith)) hsD (isBoundaryCut_dcut A v)
    have h9 : Real.exp (κg * (1 + b) * A.r) ≤ cg :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrm' (by positivity))
    have h10 : A.dg H v = (G.cutGate H (A.dcut v)).op := rfl
    rw [h10, LinkedCutAux.inv_op_eq]
    exact ⟨LinkedCutAux.isUnit_op _, h8.1.trans h9, h8.2.trans h9⟩
  have hWb : ∀ v j, ∃ τ : ℝ, 0 < τ ∧ (((cg ^ 2)⁻¹ * τ : ℝ) : ℂ) • (1 : Op (Site L) q) ≤ W v j ∧
      W v j ≤ ((cg ^ 2 * τ : ℝ) : ℂ) • (1 : Op (Site L) q) := fun v j =>
    exists_weight_bounds (t.supportedOn_M H v _) (SeamScales.isUnit_part t H _ _ _) (hgb v).1 hcg1
      (hgb v).2.1 (hgb v).2.2
  -- the matrices `K`
  have hKb : ∀ v, IsUnit (κ' v).op ∧ ‖(κ' v).op‖ ≤ BK ∧ ‖(κ' v).op⁻¹‖ ≤ BK := fun v => by
    have h9 : 2 * Real.exp (κ * (1 + b) * A.r) ≤ BK :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrm' (by positivity)))
        zero_le_two
    rw [LinkedCutAux.inv_op_eq]
    exact ⟨LinkedCutAux.isUnit_op _, (hT v).norm_κ.trans h9, (hT v).norm_κ_inv.trans h9⟩
  have hrel₀ : ∀ v, ((1 - δ / 2 : ℝ) : ℂ) • (∑ j, (a v j : ℂ) • W v j) ≤ (κ' v).op * (κ' v).opᴴ ∧
      (κ' v).op * (κ' v).opᴴ ≤ ((1 + δ / 2 : ℝ) : ℂ) • ∑ j, (a v j : ℂ) • W v j := fun v => by
    have h1 := (hT v).order_ge
    have h2 := (hT v).order_le
    rw [diskCut_Q hD₀ H v] at h1 h2
    have hS' := (hord' v).posDef.posSemidef
    obtain ⟨h3, h4⟩ := (hord' v).comp (by linarith) (by linarith) (Real.exp_nonneg _)
      (n₄.trans (by linarith)) h1 h2
    exact ⟨(OrderOnSpins.smul_mono_left hS' (by linarith)).trans h3,
      h4.trans (OrderOnSpins.smul_mono_left hS' (by linarith))⟩
  -- the new references
  have hnew := fun v => exists_disk_reference (hWs v) (hcard v) (ha₀ v) hδ (by linarith) hBK1 hcg1 (hWb v)
    (hord' v).posDef (hKb v).1 (hKb v).2.1 (hKb v).2.2 (hrel₀ v).1 (hrel₀ v).2
  choose i w hw hwlo href using hnew
  set S : Vtx A.n → Op (Site L) q := fun v => ∑ j, (w v j : ℂ) • W v (i v j) with hS
  have hsupp : ∀ v, SupportedOn (A.bandW v \ (A.dsk v).disk) (S v) := fun v =>
    SupportedOn.sum fun j _ => (hWs v _).smul _
  -- the pass
  have hz : ∀ v, A.bandW v ⊆ A.vtxBall v (A.r + 2 * A.D) := A.bandW_subset_vtxBall
  obtain ⟨c₁, c₂, c₃, c₄⟩ := disk_cones hzw hz
  let P : CutPass (Site L) q (Vtx A.n) δ Λ 1 :=
    F.pass (hL := hstep) hT S (fun v => thicken (A.bandW v) G.zw) (fun _ => 0) hsupp
      (fun v => (href v).order_le) (fun v => (href v).le_order) c₁ (fun v v' h _ => c₂ v v' h)
      (fun v => (h₄ hM (use (by linarith)) hzw hz (fun v => (F.cut v).supp_ratio.1)
        (fun v => hstep.ratio_mem _ _) (fun v => (hT v).supp_T.subset) hTc (family_eq_tiltAmp F) v).mono
          Subset.rfl Subset.rfl hΛ)
  have h8 : (1 : ℝ) ≤ (G.s : ℝ) ^ (1 / 8 : ℝ) := Real.one_le_rpow hs1 (by norm_num)
  have hhalf : Real.exp (-(G.s : ℝ) ^ (1 / 8 : ℝ)) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have := Real.add_one_le_exp ((G.s : ℝ) ^ (1 / 8 : ℝ))
    linarith
  have hfresh : ∀ v, P.Fresh v (A.dsk v).used {(A.dsk v).c} (Real.exp (-(G.s : ℝ) ^ (1 / 8 : ℝ))) := fun v =>
    (h₂ H A hD hM (use (by linarith)) (hT v) (P := P) rfl rfl rfl rfl
      (singleton_subset_iff.mpr (mem_sdiff.mpr (A.dsk v).center_notMem_used))
      (card_singleton _).le).mono n₇ hhalf
  let D' : DiskPass q A.sq δ Λ 1 (Real.exp (-(G.s : ℝ) ^ (1 / 8 : ℝ))) ρ :=
    { P with
      used := fun v => (A.dsk v).used
      x₀ := fun v => (A.dsk v).c
      Ξ := fun _ => Fin (termNumber q (m ^ 2))
      a := w
      M := fun v j => t.M H v (ofRepl A v (ξ v (i v j)))
      a_nonneg := hw
      supp_M := fun v _ => t.supportedOn_M H v _
      zone_inter_subset := A.bandW_inter_disk_subset_used
      S_eq := fun _ => rfl
      fresh := hfresh
      squares := fun _ _ hx => sq_mem_around_of_mem_bandW hx
      diam_cone := fun v => (c₃ v).mono (by omega) }
  have hloB : (2 * BK ^ 2 + 1 + lo⁻¹)⁻¹ ≤ lo := by
    rw [inv_le_comm₀ (by positivity) hlo]
    have : 0 ≤ 2 * BK ^ 2 := by positivity
    linarith
  refine ⟨D', fun v j => ofRepl A v (ξ v (i v j)), ⟨rfl, rfl, rfl, rfl, rfl, rfl, diskCuts_RO hD₀ H,
    diskCuts_Rin hD₀ H, fun _ _ => rfl, fun v j k => ((ξ v (i v j)).2 k).2.2⟩, ?_, ?_, ?_, ?_⟩
  · refine passBounds_of (P := D'.toCutPass) hBK1 (fun v => (hKb v).1) (fun v => (hKb v).2.1)
      (fun v => (hKb v).2.2) href ?_
    have : 0 < lo⁻¹ := by positivity
    linarith
  · exact fun v => ⟨(⟨0, Nat.succ_pos _⟩ : Fin (termNumber q (m ^ 2)))⟩
  · exact fun v => (Fintype.card_fin _).le
  · exact fun v j => (OrderOnSpins.smul_mono_left PosSemidef.one hloB).trans (hwlo v j)

end First

end LocalExpectations.UniformFirstPass
