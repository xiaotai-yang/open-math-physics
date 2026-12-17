import Magnets.Four.Action

/-! # Rotation invariance of each thermal segment -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee
variable {ι : Type} [DecidableEq ι] {Λ S T : Finset ι}
  {x y i j : Λ} {A B C D U V X Y : Op (Bits Λ)} {s : ι → ℝ} {z w : ℂ} {u v r t : ℝ}
open Filter Topology
variable {F G : Λ → Op Bool}
variable {p q : Direction}

structure Fixed (A : Op (Bits Λ)) : Prop where
  high : Commute (height Λ) A
  raise : Commute (shift Λ) A

lemma Fixed.mul (a : Fixed A) (b : Fixed B) : Fixed (A*B) :=
  ⟨a.high.mul_right b.high,a.raise.mul_right b.raise⟩

lemma Fixed.one : Fixed (1:Op (Bits Λ)) := ⟨Commute.one_right _,Commute.one_right _⟩

lemma Fixed.power {H : Energy (Bits Λ)} (a : Fixed H.mat) (t : ℝ) : Fixed (H.power t) := by
  rw [power_exp]
  exact ⟨(a.high.smul_right t).exp_right,(a.raise.smul_right t).exp_right⟩

structure Layer (s : ι → ℝ) (A : Op (Bits Λ)) : Prop extends Fixed A, Network s A

lemma Layer.mul (a : Layer s A) (b : Layer s B) : Layer s (A*B) :=
  ⟨a.toFixed.mul b.toFixed,a.toNetwork.mul b.toNetwork⟩

lemma Layer.one (h : Signs s) : Layer (Λ:=Λ) s 1 := ⟨Fixed.one,Network.one h⟩
end Magnets.Lee

namespace Magnets.Lee
open Filter Topology
variable {Λ S T : Region 2} {x y z w : Λ} {A B C : Op (Bits Λ)} {s : Site 2 → ℝ}
  {u v r t : ℝ} {D : Energy (Bits Λ)} {R : ℕ} {J : ℝ}
  {p q : Direction} {e : Edge 2} {E : Finset (Edge 2)} {j : Edge 2 → ℝ}
open Ward

lemma axis_charge (Λ : Region 2) (a : Axis) : charge Λ (pauli a) = spin Λ a 1 := by
  simp only [charge,spin_def,Pi.one_apply,one_smul,onsite]

lemma fixed_mat (a : Isotropic D R J E j) : Fixed D.mat := by
  have h (i : Axis) := turn_eq_zero_iff.mp (a.invariant i)
  refine ⟨by rw [height,axis_charge];exact h _,?_⟩
  have e : shift Λ = (1/2:ℂ) • (spin Λ 0 1 + Complex.I • spin Λ 1 1) := by
    simp only [shift,north_mark,charge,map_add,map_smul,Finset.smul_sum,smul_add,sum_add_distrib,
      spin_def,Pi.one_apply,one_smul,onsite]
  rw [e]
  exact ((h 0).add_left ((h 1).smul_left _)).smul_left _

lemma Aligned.layer (a : Aligned D R J E j s) (h : 0 ≤ t) :
    Layer s (D.power (-t)) := ⟨(fixed_mat a.toIsotropic).power _,a.thermal h⟩

end Magnets.Lee
