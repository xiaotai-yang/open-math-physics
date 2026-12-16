import Gibbs.Front.Series

/-! # Cancel every term disjoint from the measured commutator -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Front
open Double Alignment Purity CompactChange Register Register.Vacuum Rotation
open Direct Remote Averaging
variable {μ : Type} [Fintype μ] [DecidableEq μ]
  {d R N n r s k : ℕ} {Λ I W S : Region d} {x y : Site d} {h : I.Nonempty}
  {a b c u v C D L J M T : ℝ}
  {A B K H : Op μ}
  {p q : Index d} {V : Finset (Index d)} {Y : Index d → Op μ}
open scoped Classical

lemma commute_ham (e : Commute H K) (T : ℝ) (A : Op μ) :
    ham 1 H (ham T K A) = ham T K (ham 1 H A) := by
  simp only [ham_apply,Matrix.mul_smul,Matrix.smul_mul,←smul_sub,smul_smul]
  rw [mul_comm (((1:ℝ):ℂ) * Complex.I)]
  congr 1
  simp only [Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc,e.eq]
  rw [Matrix.mul_assoc A H K,e.eq,←Matrix.mul_assoc]
  abel

def outer (Y : Index d → Op μ) (C : ℝ) (V : Finset (Index d)) (p : Index d) :=
  total Y C (V.filter fun q => ¬touches p q)

lemma Series.cancel (g : Series Y a V) (ip : p ∈ V) (T C : ℝ) (A : Op μ) :
    defect (ham T (total Y C V)) (ham T (outer Y C V p)) (test Y p) A =
      test Y p (ham T (total Y C (V.filter (touches p))) A) := by
  have z : Commute (Y p) (outer Y C V p) := by
    apply Commute.sum_right
    intro q hq
    obtain ⟨v,w⟩ := mem_filter.mp hq
    exact (g.far p ip q v w).smul_right _
  have k : total Y C V = total Y C (V.filter (touches p)) + outer Y C V p :=
    (sum_filter_add_sum_filter_not V (touches p) (fun q => (C:ℂ) • Y q)).symm
  rw [defect,k,ham_add,map_add,test,commute_ham z,add_sub_cancel_right]

end Gibbs.Front
