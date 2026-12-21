import JointAreaLaws.Gates

/-!
Real-time generators on the full box and the three overlapping regions.
The sign allows propagation in either time direction. Only the original
fixed Hamiltonian is used, including between inserted local gates.
-/
noncomputable section
namespace JointAreaLaws
open Matrix Gibbs CkgGap Finset NormedSpace
open scoped Matrix.Norms.L2Operator

section Flow
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def flow (K : Op ι) (t : ℝ) := NormedSpace.exp ((t:ℂ) • K)

@[simp] theorem flow_zero (K : Op ι) : flow K 0 = 1 := by simp [flow]

theorem flow_one (K : Op ι) : flow K 1 = NormedSpace.exp K := by simp [flow]

theorem flow_unit {K : Op ι} (h : Kᴴ = -K) (t : ℝ) : flow K t ∈ unitary (Op ι) := by
  letI := NormedAlgebra.restrictScalars ℚ ℂ (Op ι)
  apply exp_mem_unitary_of_mem_skewAdjoint
  rw [skewAdjoint.mem_iff,star_eq_conjTranspose,conjTranspose_smul,h,Complex.star_def,Complex.conj_ofReal,smul_neg]

theorem flow_star {K : Op ι} (h : Kᴴ = -K) (t : ℝ) : (flow K t)ᴴ = flow K (-t) := by
  rw [flow,flow,← Matrix.exp_conjTranspose,conjTranspose_smul,h,Complex.star_def,Complex.conj_ofReal,smul_neg,Complex.ofReal_neg,neg_smul]

theorem flow_cancel {K : Op ι} (h : Kᴴ = -K) (t : ℝ) :
    flow K t * flow K (-t) = 1 := by
  rw [← flow_star h t]; exact (flow_unit h t).2

theorem flow_deriv (K : Op ι) (t : ℝ) : HasDerivAt (flow K) (K * flow K t) t :=
  hasDerivAt_exp_smul_const' K t

theorem flow_deriv' (K : Op ι) (t : ℝ) : HasDerivAt (flow K) (flow K t * K) t :=
  hasDerivAt_exp_smul_const K t

end Flow

namespace Box
variable {D d R : ℕ} {b : ℝ} {Λ : Box D d}

structure Window (Λ : Box D d) (R : ℕ) (b : ℝ) where
  H : Λ.Local R b
  A : Λ.Region
  C : Λ.Region
  far : ∀ i ∈ A, ∀ j ∈ C, R < Λ.distance i j
  phase : ℂ
  conj : star phase = -phase
  modulus : ‖phase‖ = 1

namespace Window
variable (W : Λ.Window R b)
abbrev AB := W.Cᶜ
abbrev BC := W.Aᶜ
abbrev B := W.AB ∩ W.BC

def term (Z : Λ.Region) := W.phase • W.H.term Z
def gen (S : Λ.Region) := ∑ Z : Λ.Region with Z ⊆ S, W.term Z
def K := W.phase • W.H.E.mat
abbrev T := W.gen W.BC
abbrev J := W.gen W.AB
abbrev O := W.gen W.B

theorem disjoint : Disjoint W.A W.C := disjoint_left.mpr fun i hi hj => by
  have := W.far i hi i hj; simp at this

theorem sub : W.C ⊆ W.BC := fun _ hi => mem_compl.mpr (disjoint_right.mp W.disjoint hi)

theorem term_local (Z : Λ.Region) : Λ.Supported Z (W.term Z) :=
  (W.H.support Z).smul _

theorem gen_local (S : Λ.Region) : Λ.Supported S (W.gen S) :=
  Supported.sum _ _ fun Z h => (W.term_local Z).mono (mem_filter.mp h).2

theorem flow_local (S : Λ.Region) (t : ℝ) : Λ.Supported S (flow (W.gen S) t) := by
  rw [flow]
  exact ((W.gen_local S).smul _).exp

theorem term_star (Z : Λ.Region) : (W.term Z)ᴴ = -W.term Z := by
  rw [term,conjTranspose_smul,W.conj,(W.H.hermitian Z).eq,neg_smul]

@[simp] theorem term_norm (Z : Λ.Region) : ‖W.term Z‖ = ‖W.H.term Z‖ := by
  rw [term,norm_smul,W.modulus,one_mul]

theorem gen_star (S : Λ.Region) : (W.gen S)ᴴ = -W.gen S := by
  rw [gen,conjTranspose_sum,← Finset.sum_neg_distrib]
  exact sum_congr rfl fun _ _ => W.term_star _

theorem K_star : W.Kᴴ = -W.K := by
  rw [K,conjTranspose_smul,W.conj,W.H.E.hermitian.eq,neg_smul]

theorem K_sum : W.K = ∑ Z, W.term Z := by rw [K,W.H.total,Finset.smul_sum]; rfl

theorem K_sub (S : Λ.Region) : W.K - W.gen S =
    ∑ Z : Λ.Region with ¬ Z ⊆ S, W.term Z := by
  rw [K_sum,gen,← sum_filter_add_sum_filter_not univ (fun Z => Z ⊆ S) W.term,
    add_sub_cancel_left]

theorem misses_A {Z : Λ.Region} (hz : W.H.term Z ≠ 0) (hc : ¬ Z ⊆ W.AB) :
    Z ⊆ W.BC := by
  obtain ⟨j,hj,hc'⟩ := not_subset.mp hc
  intro i hi
  apply mem_compl.mpr
  intro ha
  exact (W.far i ha j (by simpa [AB] using hc')).not_ge (W.H.range Z hz i hi j hj)

theorem cancel : W.T - W.O = W.K - W.J := by
  have he : W.T = W.O + (W.K - W.J) := by
    rw [K_sub]
    unfold T O B gen
    rw [← sum_filter_add_sum_filter_not (univ.filter fun Z => Z ⊆ W.BC)
      (fun Z => Z ⊆ W.AB) W.term]
    congr 1
    · rw [filter_filter]
      congr 1
      ext z
      simp [subset_inter_iff,and_comm]
    · rw [filter_filter]
      refine sum_subset ?_ ?_
      · exact fun i h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.2⟩
      · intro i hi hn
        by_cases h : W.H.term i = 0
        · simp [term,h]
        exact (hn (mem_filter.mpr ⟨mem_univ _,W.misses_A h (mem_filter.mp hi).2,
          (mem_filter.mp hi).2⟩)).elim
  rw [he,add_sub_cancel_left]

end Window
end Box
end JointAreaLaws
