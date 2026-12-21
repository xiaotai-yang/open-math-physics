import JointAreaLaws.Zones

/-! A localized matrix unit factors on every partition. Its factor on a
disjoint region is the identity, and all factors are contractions. -/
noncomputable section
namespace JointAreaLaws.Box
open Gibbs CkgGap Matrix Finset
open scoped Matrix.Norms.L2Operator Kronecker Classical

variable {D d k : ℕ} {Λ : Box D d} {Z : Λ.Region} (a b : Λ.Basis Z)

def compatible (i : Λ.Point) (x y : Fin (Λ.spin i + 1)) : Prop :=
  if h : i ∈ Z then x = a ⟨i,h⟩ ∧ y = b ⟨i,h⟩ else x = y

def selector (S : Λ.Region) : Op (Λ.Basis S) :=
  Matrix.of fun x y => if ∀ i : ↥S, compatible a b i.val (x i) (y i) then 1 else 0

theorem selector_id (S : Λ.Region) (h : Disjoint S Z) : selector a b S = 1 := by
  ext x y
  have e : (∀ i : ↥S, compatible a b i.val (x i) (y i)) ↔ x = y := by
    rw [funext_iff]
    exact forall_congr' fun i => by rw [compatible,dif_neg (disjoint_left.mp h i.property)]
  simp only [selector,of_apply,Matrix.one_apply,e]

theorem selector_split (S : Λ.Region) :
    let f := (Λ.halves Z S).symm
    let h : S ∩ Z ⊆ Z := inter_subset_right
    selector a b S =
      (matKron (Matrix.single (within h a) (within h b) 1)
        (1 : Op (Λ.Basis (S \ Z)))).submatrix f f := by
  intro f h
  ext x y
  have e : (∀ i : ↥S, compatible a b i.val (x i) (y i)) ↔
      ((f x).1 = within h a ∧ (f y).1 = within h b) ∧ (f x).2 = (f y).2 := by
    constructor
    · intro hx
      refine ⟨⟨?_,?_⟩,?_⟩
      · funext i
        obtain ⟨hs,hz⟩ := mem_inter.mp i.property
        have k := hx ⟨i.val,hs⟩
        rw [compatible,dif_pos hz] at k
        exact k.1
      · funext i
        obtain ⟨hs,hz⟩ := mem_inter.mp i.property
        have k := hx ⟨i.val,hs⟩
        rw [compatible,dif_pos hz] at k
        exact k.2
      · funext i
        obtain ⟨hs,hz⟩ := mem_sdiff.mp i.property
        have k := hx ⟨i.val,hs⟩
        rw [compatible,dif_neg hz] at k
        exact k
    · rintro ⟨⟨ha,hb⟩,he⟩ i
      unfold compatible
      split
      · rename_i hi
        let j : ↥(S ∩ Z) := ⟨i.val,mem_inter.mpr ⟨i.property,hi⟩⟩
        exact ⟨congrFun ha j,congrFun hb j⟩
      · rename_i hi
        exact congrFun he ⟨i.val,mem_sdiff.mpr ⟨i.property,hi⟩⟩
  simp only [selector,of_apply,e,submatrix_apply,matKron,single_apply,Matrix.one_apply]
  simp only [ite_and,mul_ite,mul_one,mul_zero]
  split_ifs <;> first | rfl | grind

theorem selector_norm (S : Λ.Region) : ‖selector a b S‖ ≤ 1 := by
  change opNorm _ ≤ _
  rw [selector_split]
  rw [← sx_zero, sx_relabel,sx_zero]
  apply (op_kron_le _ _).trans
  rw [← sx_zero, sx_single _ le_rfl,one_mul,opNorm_one]

theorem lift_unit (x y : Λ.Config) :
    Λ.lift Z (Matrix.single a b 1) x y =
      if ∀ i, compatible a b i (x i) (y i) then 1 else 0 := by
  have e : (∀ i, compatible a b i (x i) (y i)) ↔
      (((Λ.split Z).symm x).1 = a ∧ ((Λ.split Z).symm y).1 = b) ∧
      (∀ i, i ∉ Z → x i = y i) := by
    constructor
    · intro h
      refine ⟨⟨?_,?_⟩,?_⟩
      · funext i
        have k := h i.val
        rw [compatible,dif_pos i.property] at k
        exact k.1
      · funext i
        have k := h i.val
        rw [compatible,dif_pos i.property] at k
        exact k.2
      · intro i hi
        simpa [compatible,hi] using h i
    · rintro ⟨⟨ha,hb⟩,he⟩ i
      unfold compatible
      split
      · rename_i hi; exact ⟨congrFun ha ⟨i,hi⟩,congrFun hb ⟨i,hi⟩⟩
      · rename_i hi; exact he i hi
  simp only [lift_apply,single_apply,e]
  simp only [ite_and,mul_ite,mul_one,mul_zero]
  split_ifs <;> first | rfl | grind

namespace Zones
variable (P : Λ.Zones k)

theorem unit_word :
    (Λ.lift Z (Matrix.single a b 1)).submatrix P.pack P.pack =
    word (selector a b P.L) (selector a b P.R) (fun i => selector a b (P.M i)) := by
  ext x y
  simp only [submatrix_apply,lift_unit,P.forall_zone]
  simp only [word,of_apply,selector,Fintype.prod_ite_zero,prod_const_one]
  simp only [ite_and,mul_ite,mul_one,mul_zero]
  split_ifs <;> rfl

/-- Range expressed as confinement to adjacent levels. -/
def Adjacent (Z : Λ.Region) : Prop :=
  ∃ j : Fin (k+1), ∀ x ∈ Z, P.level x = j.val ∨ P.level x = j.val + 1

theorem link_unit (h : P.Adjacent Z) :
    Net.Link ((Λ.lift Z (Matrix.single a b 1)).submatrix P.pack P.pack) := by
  rw [unit_word]
  obtain ⟨j,hj⟩ := h
  let Q : Net (Λ.Basis P.L) (Λ.Basis P.R) P.slabs Bool :=
    ⟨fun s => if s then selector a b P.L else 1,
     fun s => if s then selector a b P.R else 1,
     fun r s t => if s || t then selector a b (P.M r) else 1⟩
  refine ⟨Q,j,?_,?_,?_,?_,?_⟩
  · intro s; cases s
    · exact (opNorm_one).le
    · exact selector_norm a b _
  · intro s; cases s
    · exact (opNorm_one).le
    · exact selector_norm a b _
  · intro i s t
    dsimp only [Q]
    split
    · exact selector_norm a b _
    · exact opNorm_one.le
  · exact word_one
  · have he (n : ℕ) (hne : n ≠ j.val) (hne' : n ≠ j.val + 1) :
        selector a b (P.zone n) = 1 := by
      apply selector_id
      exact disjoint_left.mpr fun x hx hz => by
        have := P.mem.mp hx
        rcases hj x hz with h|h <;> omega
    have hl : Q.left (Net.choiceAt j 0) = selector a b P.L := by
      by_cases h : (0 : Fin (k+1)) = j
      · simp [Q,Net.choiceAt,h]
      · simp only [Q,Net.choiceAt,decide_eq_true_eq,if_neg h]
        have : (0 : Fin (k+1)).val = 0 := rfl
        exact (he 0 (by omega) (by omega)).symm
    have hr : Q.right (Net.choiceAt j (Fin.last k)) = selector a b P.R := by
      by_cases h : Fin.last k = j
      · simp [Q,Net.choiceAt,h]
      · simp only [Q,Net.choiceAt,decide_eq_true_eq,if_neg h]
        have : (Fin.last k).val = k := rfl
        exact (he (k+1) (by omega) (by omega)).symm
    have hm (i : Fin k) :
        Q.mid i (Net.choiceAt j i.castSucc) (Net.choiceAt j i.succ) = selector a b (P.M i) := by
      simp only [Q,Net.choiceAt,Bool.or_eq_true,decide_eq_true_eq]
      split
      · rfl
      · rename_i h
        simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] at h
        exact (he (i.val+1) (by omega) (by omega)).symm
    unfold Net.term
    rw [hl,hr]
    simp only [hm]

end Zones
end JointAreaLaws.Box
