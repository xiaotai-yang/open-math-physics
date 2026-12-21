import JointAreaLaws.Support

/-! Subadditivity from strong subadditivity with a one-dimensional buffer,
and the chain-rule bound on arbitrary subregions of a finite box. -/
noncomputable section
namespace JointAreaLaws
open Gibbs Matrix CkgGap Finset
open scoped Kronecker ComplexOrder

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem S_eq_vn (ρ : State ι) : S ρ = vnEntropy ρ.psd := by
  rw [vnEntropy_eq_of_unitary_diag ρ.psd ρ.unit ρ.p rfl, S, State.negEntropy]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rcases (ρ.pos i).eq_or_lt with e|e
  · simp [xlogx,← e]
  · rw [xlogx,if_neg (not_le.mpr e)]

theorem S_vn_of_mat (σ : State ι) {X : Op ι} (h : X.PosSemidef) (e : σ.mat = X) :
    S σ = vnEntropy h := (S_eq_vn σ).trans (vnEntropy_congr _ _ e)

theorem S_unit (ρ : State Unit) : S ρ = 0 := by
  have h := ρ.sum
  simp only [Fintype.sum_unique] at h
  simp [S,State.negEntropy,h]

theorem subadditivity [Nonempty ι] [Nonempty κ] (ρ : State (ι × κ)) :
    S ρ ≤ S (left ρ) + S (right ρ) := by
  let e := Equiv.prodCongr (Equiv.prodUnique ι Unit) (Equiv.refl κ)
  let τ := ρ.relabel e
  let u := (left ρ).relabel (Equiv.prodUnique ι Unit)
  let v := (right ρ).relabel (Equiv.uniqueProd κ Unit)
  have hu : u.mat = matPtrace2 τ.mat := by
    rw [show u = (left ρ).relabel _ from rfl, State.relabel_mat, left_mat]
    unfold τ
    rw [State.relabel_mat]
    rfl
  have hv : v.mat = matPtrace1 (matReindex (Equiv.prodAssoc ι Unit κ).symm τ.mat) := by
    unfold v τ
    rw [State.relabel_mat, right_mat, State.relabel_mat]
    rfl
  have hw : (right u).mat = matPtrace1 (matPtrace2 τ.mat) := by rw [right_mat,hu]
  have hh := strong_subadditivity τ.psd
  have ht : S τ + S (right u) ≤ S u + S v := by
    rw [S_eq_vn τ, S_vn_of_mat _ (posSemidef_matPtrace1 (posSemidef_matPtrace2 τ.psd)) hw,
      S_vn_of_mat _ (posSemidef_matPtrace2 τ.psd) hu,
      S_vn_of_mat _ (posSemidef_matPtrace1 (matReindex_posSemidef _ τ.psd)) hv]
    exact hh
  simpa only [τ,u,v,S_unit,S_relabel,add_zero] using ht

namespace Box
variable {D d : ℕ} (Λ : Box D d) {A B Y : Λ.Region}

/-- Split a subsystem Y using any partition of it into A and B. -/
def partition (h : A ∪ B = Y) (dis : Disjoint A B) :
    Λ.Basis A × Λ.Basis B ≃ Λ.Basis Y where
  toFun a i := if hi : i.val ∈ A then a.1 ⟨i.val,hi⟩ else
    a.2 ⟨i.val,(mem_union.mp (h.symm ▸ i.property)).resolve_left hi⟩
  invFun x := (fun i => x ⟨i.val,h ▸ mem_union_left _ i.property⟩,
    fun i => x ⟨i.val,h ▸ mem_union_right _ i.property⟩)
  left_inv a := by
    apply Prod.ext
    · funext i; exact dif_pos i.property
    · funext i; exact dif_neg (disjoint_right.mp dis i.property)
  right_inv x := by funext i; simp

def reduce (ρ : State Λ.Config) (A : Λ.Region) := left (Λ.onCut A ρ)

theorem reduce_mean (ρ : State Λ.Config) (A : Λ.Region) (L : Op (Λ.Basis A)) :
    (Λ.reduce ρ A).mean L = ρ.mean (Λ.lift A L) := by
  rw [reduce, left_mean, onCut, ← ρ.relabel_mean (Λ.split A) (Λ.lift A L)]
  simp [lift,submatrix_submatrix]

theorem lift_partition (h : A ∪ B = Y) (dis : Disjoint A B) (L : Op (Λ.Basis A)) :
    Λ.lift Y ((L ⊗ₖ (1 : Op (Λ.Basis B))).submatrix
      (Λ.partition h dis).symm (Λ.partition h dis).symm) = Λ.lift A L := by
  ext x y
  rw [lift_apply, lift_apply]
  have e : ((Λ.partition h dis).symm ((Λ.split Y).symm x).1).2 =
      ((Λ.partition h dis).symm ((Λ.split Y).symm y).1).2 ↔
      ∀ i ∈ B, x i = y i := by
    constructor
    · intro he i hi; exact congrFun he ⟨i,hi⟩
    · intro he; funext i; exact he _ i.property
  have hx : (∀ i, i ∉ A → x i = y i) ↔
      (∀ i ∈ B, x i = y i) ∧ (∀ i, i ∉ Y → x i = y i) := by
    constructor
    · intro he
      exact ⟨fun i hi => he i (disjoint_right.mp dis hi),
        fun i hi => he i fun ha => hi (h ▸ mem_union_left _ ha)⟩
    · rintro ⟨hb,hy⟩ i hi
      by_cases hY : i ∈ Y
      · exact hb _ ((mem_union.mp (h.symm ▸ hY)).resolve_left hi)
      · exact hy i hY
  simp only [submatrix_apply, kroneckerMap_apply, Matrix.one_apply, e, hx]
  split_ifs <;> simp only [mul_one,mul_zero] <;> first | rfl | tauto

theorem reduce_partition (ρ : State Λ.Config) (h : A ∪ B = Y) (dis : Disjoint A B) :
    (left ((Λ.reduce ρ Y).relabel (Λ.partition h dis))).mat = (Λ.reduce ρ A).mat := by
  apply State.mat_ext
  intro L
  let e := Λ.partition h dis
  have k := (Λ.reduce ρ Y).relabel_mean e
    ((L ⊗ₖ (1 : Op (Λ.Basis B))).submatrix e.symm e.symm)
  rw [Λ.reduce_mean, Λ.lift_partition h dis L] at k
  rw [left_mean, Λ.reduce_mean]
  simpa [e,submatrix_submatrix] using k

theorem region_subadditivity (ρ : State Λ.Config) (h : A ∪ B = Y) (dis : Disjoint A B) :
    Λ.regionEntropy ρ Y ≤ Λ.regionEntropy ρ A + Λ.regionEntropy ρ B := by
  let τ := (Λ.reduce ρ Y).relabel (Λ.partition h dis)
  have h' : B ∪ A = Y := (union_comm _ _).trans h
  have er : (right τ).mat =
      (left ((Λ.reduce ρ Y).relabel (Λ.partition h' dis.symm))).mat := by
    unfold τ
    rw [right_mat,left_mat,State.relabel_mat,State.relabel_mat]
    ext a b
    unfold matPtrace1 matPtrace2
    refine sum_congr rfl fun c _ => ?_
    have he (x : Λ.Basis B) : Λ.partition h dis (c,x) = Λ.partition h' dis.symm (x,c) := by
      funext i
      change (if hi : i.val ∈ A then _ else _) = (if hi : i.val ∈ B then _ else _)
      have hmem := mem_union.mp (show i.val ∈ A ∪ B from h.symm ▸ i.property)
      split_ifs with ha hb hb
      · exact False.elim (disjoint_left.mp dis ha hb)
      · rfl
      · rfl
      · tauto
    simp only [submatrix_apply,he]
  have he := subadditivity τ
  rw [S_congr (er.trans (Λ.reduce_partition ρ h' dis.symm))] at he
  unfold τ at he
  rw [S_relabel,S_congr (Λ.reduce_partition ρ h dis)] at he
  exact he

theorem cmi_le_mi (ρ : State Λ.Config) (dis : Disjoint A B) :
    Λ.cmi ρ A B ≤ Λ.mi ρ A := by
  have e : A ∪ (A ∪ B)ᶜ = Bᶜ := by
    ext i
    simp only [mem_union, mem_compl]
    have k : i ∈ A → i ∈ B → False := fun ha hb => disjoint_left.mp dis ha hb
    tauto
  have f : Disjoint A (A ∪ B)ᶜ := disjoint_left.mpr fun i hi hnot =>
    (mem_compl.mp hnot) (mem_union_left _ hi)
  rw [cmi, mi_eq]
  linarith [Λ.region_subadditivity ρ e f]

end Box
end JointAreaLaws
