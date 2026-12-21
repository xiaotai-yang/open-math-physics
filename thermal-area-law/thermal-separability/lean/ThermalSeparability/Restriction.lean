import ThermalSeparability.HighTemperature

/-!
Exact passage from the full product cone to any disjoint pair of subsystems.
No approximate comparison, support condition on the marginals or trace
normalization loss is needed.
-/
noncomputable section
namespace ThermalSeparability
open Matrix Finset Gibbs JointAreaLaws CkgGap
open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker

section
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

omit [DecidableEq α] [DecidableEq β] in
theorem trace_permute (e : β ≃ α) (X : Op α) :
    (X.submatrix e e).trace = X.trace :=
  e.sum_comp fun i => X i i

theorem single_product {X : Op (α × β)} (hp : X.PosSemidef) (ht : X.trace = 1)
    (L : Op α) (R : Op β) (c : ℂ) (h : X = c • (L ⊗ₖ R)) : Separable X := by
  let ρ := State.ofMatrix X hp ht
  have hprod : ((left ρ).prod (right ρ)).mat = X := by
    rw [State.prod_mat, left_mat,right_mat, show ρ.mat = X from State.ofMatrix_mat _ _ _]
    rw [h, matPtrace2_smul,matPtrace1_smul]
    have h1 : matPtrace2 (L ⊗ₖ R) = R.trace • L := matPtrace2_matKron L R
    have h2 : matPtrace1 (L ⊗ₖ R) = L.trace • R := matPtrace1_matKron L R
    rw [h1,h2,smul_smul,smul_smul,smul_kronecker,kronecker_smul,smul_smul]
    rw [h,trace_smul,smul_eq_mul,trace_kronecker] at ht
    have hc : c * R.trace * (c * L.trace) = c := by
      calc
        _ = c * (c * (L.trace * R.trace)) := by ring
        _ = c := by rw [ht,mul_one]
    rw [hc]
  rw [← hprod]
  exact product_separable _ _

def realPartMap (f : Op α →ₗ[ℂ] Op β) : Op α →ₗ[ℝ] Op β where
  toFun X := f X
  map_add' := map_add f
  map_smul' t X :=
    (congrArg f (Complex.coe_smul t X).symm).trans
      ((map_smul f (t:ℂ) X).trans (Complex.coe_smul _ _))

end

variable {D d r : ℕ} {Λ : Box D d} {A C : Λ.Region} {b : ℝ}

def keep (dis : Disjoint A C) : Op Λ.Config →ₗ[ℂ] Op (Λ.Basis A × Λ.Basis C) where
  toFun X :=
    let e := Λ.partition (Y := A ∪ C) rfl dis
    (matPtrace2 (Λ.across (A ∪ C) X)).submatrix e e
  map_add' X Y := by simp only [Box.across,submatrix_add,Pi.add_apply,matPtrace2_add]
  map_smul' z X := by
    simp only [Box.across, submatrix_smul, Pi.smul_apply, matPtrace2_smul,RingHom.id_apply]

theorem keep_eq (dis : Disjoint A C) (ρ : State Λ.Config) :
    keep dis ρ.mat = (joint Λ ρ dis).mat := by
  simp only [keep,LinearMap.coe_mk,AddHom.coe_mk,joint,State.relabel_mat,
    Box.reduce,left_mat,Box.onCut,Box.across]

theorem keep_trace (dis : Disjoint A C) (X : Op Λ.Config) :
    (keep dis X).trace = X.trace := by
  simp only [keep,LinearMap.coe_mk,AddHom.coe_mk,Box.across,trace_permute,trace_matPtrace2]

theorem keep_psd (dis : Disjoint A C) {X : Op Λ.Config} (h : X.PosSemidef) :
    (keep dis X).PosSemidef :=
  (posSemidef_matPtrace2 (h.submatrix (Λ.split (A ∪ C)))).submatrix (Λ.partition rfl dis)

theorem keep_word (dis : Disjoint A C) (v : Factors Λ) (c : ℂ) :
    keep dis (c • ket (word Λ v)) =
    (c * (ket (piece v (A ∪ C)ᶜ)).trace) • (ket (piece v A) ⊗ₖ ket (piece v C)) := by
  rw [map_smul]
  let S := A ∪ C
  let e := Λ.partition (Y := S) rfl dis
  have he : Λ.across S (ket (word Λ v)) = matKron (ket (piece v S)) (ket (piece v Sᶜ)) :=
    ket_tensor (Λ.split S) _ _ _ (piece_pack v S)
  change c • (matPtrace2 (Λ.across S _)).submatrix e e = _
  rw [he,matPtrace2_matKron]
  simp only [submatrix_smul,Pi.smul_apply,smul_smul]
  rw [ket_tensor e _ _ _ (piece_pair v S rfl dis)]

theorem FullySeparable.restrict {ρ : State Λ.Config} (h : FullySeparable Λ ρ)
    (dis : Disjoint A C) : Separable (joint Λ ρ dis).mat := by
  rw [← keep_eq]
  have cv : Convex ℝ {X : Op Λ.Config | Separable (keep dis X)} :=
    (convex_convexHull ℝ _).linear_preimage (realPartMap (keep dis))
  apply convexHull_min _ cv h
  rintro X ⟨ht,v,c,hc,rfl⟩
  exact single_product (keep_psd dis ((ket_psd _).smul (Complex.nonneg_iff.mpr ⟨hc, rfl⟩)))
    ((keep_trace dis _).trans ht) _ _ _ (keep_word dis v c)

/-- In the exact regime the two-region comparison can be chosen to
be the original joint state, for arbitrary disjoint regions. -/
theorem hot_exact (H : Λ.Local r b) (hb : 0 ≤ b) (hc : b ≤ threshold D d r)
    (dis : Disjoint A C) : Approx (joint Λ H.σ dis) 0 :=
  Approx.exact ((high_temperature_range H hb hc).restrict dis)

end ThermalSeparability
