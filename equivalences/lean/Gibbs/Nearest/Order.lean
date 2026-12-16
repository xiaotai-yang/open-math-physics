import Gibbs.Weight.Transport
import Gibbs.Rotation.Signal
import Gibbs.Moment.Shift

/-! # Order sites by their distance from the chosen center -/
noncomputable section
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Nearest
open Direct Register Purity Alignment Double Remote Rotation Sandwich Weight
variable {d n m p q k s r : ℕ} {Λ I J : Region d} {x y z : Site d}
  {D : Layout d} {v : Vacuum D} {A B L : Op (D.V Λ)} {a b c C δ ε : ℝ}


structure Earlier (x y : Site d) (S I : Region d) : Prop where
  subset : I ⊆ S
  inside : ∀ z ∈ S, Weight.sep x z < Weight.sep x y → z ∈ I
  outside : ∀ z ∈ I, Weight.sep x z ≤ Weight.sep x y

lemma prior (h : Earlier x y (I.erase z) J)
    (p : Weight.sep x y ≤ Weight.sep x z) : Earlier x y I J := by
  refine ⟨h.subset.trans (erase_subset _ _),?_,h.outside⟩
  intro w l g
  have n : w ≠ z := by rintro rfl;omega
  exact h.inside _ (mem_erase.mpr ⟨n,l⟩) g

lemma final_site (h : ∀ z ∈ I, Weight.sep x z ≤ Weight.sep x y) :
    Earlier x y I (I.erase y) := by
  refine ⟨erase_subset _ _,?_,fun z l => h z (mem_erase.mp l).2⟩
  intro z l g
  refine mem_erase.mpr ⟨?_,l⟩
  rintro rfl
  exact (lt_irrefl _ g)

lemma joined (v : Vacuum D) (Λ : Region d) (p : y ∈ I) :
    miss v Λ (I.erase y) + pass v Λ (I.erase y) * miss v Λ {y} = miss v Λ I := by
  rw [miss,miss,miss,Matrix.mul_sub,mul_one,pass_mul,union_comm,
    singleton_union,insert_erase p]
  abel

end Gibbs.Nearest
