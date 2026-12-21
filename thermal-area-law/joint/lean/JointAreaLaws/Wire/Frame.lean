import JointAreaLaws.Wire.Diagonal
import JointAreaLaws.Lower.Boltzmann

/-! Every choice of signs occurs. To prescribe the next sign, project
onto it or flip a vector in the opposite eigenspace. -/
noncomputable section
namespace JointAreaLaws.Wire
open Matrix Gibbs Real Finset Lower
open scoped ComplexOrder MatrixOrder
variable {I X : Type} [Fintype I] [Fintype X] [DecidableEq I] [DecidableEq X]

def sign (b : Bool) : ℂ := if b then 1 else -1

theorem sign_sq (b) : sign b * sign b = 1 := by cases b <;> simp [sign]
theorem sign_star (b) : star (sign b) = sign b := by cases b <;> simp [sign]

omit [DecidableEq X] in
theorem mass_c (v : X → ℂ) : star v ⬝ᵥ v = (mass v:ℂ) := by
  simp only [mass,dotProduct,Complex.ofReal_sum,Pi.star_apply]
  apply sum_congr rfl
  intro x _
  rw [Complex.star_def,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]

omit [DecidableEq X] in
theorem normalize {v : X → ℂ} (h : v ≠ 0) :
    star ((√(mass v):ℂ)⁻¹ • v) ⬝ᵥ ((√(mass v):ℂ)⁻¹ • v) = 1 := by
  have he := mass_pos h
  rw [star_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    mass_c,Complex.star_def,map_inv₀,Complex.conj_ofReal,
    ← mul_assoc,← mul_inv,← Complex.ofReal_mul,mul_self_sqrt he.le,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr he.ne')]

omit [DecidableEq X] in
theorem signs_orthogonal {M : Op X} (h : Mᴴ = M) {u v : X → ℂ} {a b : Bool}
    (hu : M *ᵥ u = sign a • u) (hv : M *ᵥ v = sign b • v) (he : a ≠ b) :
    star u ⬝ᵥ v = 0 := by
  have ht : star (M *ᵥ u) ⬝ᵥ v = star u ⬝ᵥ (M *ᵥ v) := by
    rw [star_mulVec,h,dotProduct_mulVec]
  rw [hu,hv,star_smul,smul_dotProduct,dotProduct_smul,sign_star,smul_eq_mul,smul_eq_mul] at ht
  by_contra hn
  have e := mul_right_cancel₀ hn ht
  cases a <;> cases b <;> first | contradiction | norm_num [sign] at e

namespace Pair
variable (G : Pair I X)

omit [Fintype I] in
theorem set_vector [Nonempty X] (b : I → Bool) (s : Finset I) :
    ∃ v : X → ℂ, v ≠ 0 ∧ ∀ i ∈ s,G.spin i *ᵥ v = sign (b i) • v := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨x⟩ := ‹Nonempty X›
    exact ⟨fun _ => 1,fun h => one_ne_zero (congrFun h x),by simp⟩
  | @insert i s hi ih =>
    obtain ⟨v,hv,he⟩ := ih
    let r := sign (b i)
    have hh : r*r = 1 := sign_sq _
    by_cases hn : G.spin i *ᵥ v + r • v = 0
    · have hn' := eq_neg_of_add_eq_zero_left hn
      refine ⟨G.L.op i *ᵥ v,?_,?_⟩
      · intro h
        have h' := congrArg ((G.L.op i) *ᵥ ·) h
        dsimp only at h'
        rw [mulVec_mulVec,G.L.square,one_mulVec,mulVec_zero] at h'
        exact hv h'
      intro j hj
      rcases mem_insert.mp hj with h|h
      · subst j
        rw [mulVec_mulVec,(G.left_anti i).symm,neg_mulVec,← mulVec_mulVec,hn',
          mulVec_neg,neg_neg,mulVec_smul]
      rw [mulVec_mulVec,(G.flip_comm (show i ≠ j from by rintro rfl;contradiction)).eq.symm,
        ← mulVec_mulVec,he _ h,mulVec_smul]
    refine ⟨_,hn,?_⟩
    intro j hj
    rcases mem_insert.mp hj with h|h
    · subst j
      change _ = r • _
      rw [mulVec_add,mulVec_mulVec,G.spin_square,one_mulVec,mulVec_smul,smul_add,
        smul_smul,hh,one_smul,add_comm]
    rw [mulVec_add,mulVec_mulVec,(G.spin_comm j i).eq,← mulVec_mulVec,mulVec_smul,he _ h,
      mulVec_smul,smul_add,smul_comm r]

theorem normalized_vector [Nonempty X] (b : I → Bool) :
    ∃ v : X → ℂ, star v ⬝ᵥ v = 1 ∧ ∀ i,G.spin i *ᵥ v = sign (b i) • v := by
  obtain ⟨v,hv,he⟩ := G.set_vector b univ
  refine ⟨_,normalize hv,fun i => ?_⟩
  rw [mulVec_smul,he _ (mem_univ _),smul_comm]

abbrev Words (I : Type) := I → Bool

variable (F : Pair I (Words I))

def vector (b : Words I) := (F.normalized_vector b).choose

theorem vector_spec (b : Words I) (i : I) : F.spin i *ᵥ F.vector b = sign (b i) • F.vector b :=
  (F.normalized_vector b).choose_spec.2 i

def frame : Op (Words I) := Matrix.of fun x b => F.vector b x

theorem frame_unit : F.frame ∈ unitary (Op (Words I)) := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  ext b c
  change star (F.vector b) ⬝ᵥ F.vector c = (1 : Op (Words I)) b c
  rw [Matrix.one_apply]
  by_cases h : b = c
  · subst c
    rw [if_pos rfl]
    exact (F.normalized_vector b).choose_spec.1
  rw [if_neg h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact signs_orthogonal (F.spin_star i) (F.vector_spec b i) (F.vector_spec c i) hi

end Pair
end JointAreaLaws.Wire
