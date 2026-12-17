import Magnets.Lee.Gate

/-! # Reality and positivity of the elementary exchange step -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee
variable {ι : Type} [DecidableEq ι] {Λ S T : Finset ι}
  {x y : Λ} {A B C D : Op (Bits Λ)} {s : ι → ℝ} {z w : ℂ} {u v r t : ℝ}
open Filter Topology
variable {F G : Λ → Op Bool}
variable {p q : Direction}

lemma pair_conj (x y : Λ) (a : Axis) (i j k l : Bits Λ) :
    conj (onsite Λ (x,a) i j * onsite Λ (y,a) k l) =
    onsite Λ (x,a) i j * onsite Λ (y,a) k l := by
  classical
  simp only [onsite,atSite_apply]
  split_ifs <;> try simp
  fin_cases a <;> simp [pauli] <;> split_ifs <;> simp

lemma plain_dot (x y : Λ) : Plain (dot x y) := by
  intro i j
  simp only [dot,Matrix.sum_apply,Matrix.mul_apply,map_sum,pair_conj]

lemma bridge_real (s : ι → ℝ) (x y : Λ) : Plain (bridge s x y) :=
  (Plain.one.add ((plain_dot x y).scale _)).scale _

theorem exchange_step (g : Signs s) (h : x ≠ y) (v : 0 ≤ t) :
    Network s (1 + (t:ℂ) • bridge s x y) :=
  ⟨g,(gate g h v).closed,Plain.one.add ((bridge_real s x y).scale _)⟩

lemma bridge_id (s : ι → ℝ) (x y : Λ) : (2:ℂ) • bridge s x y - 1 =
    ((s x.val*s y.val:ℝ):ℂ) • dot x y := by
  rw [bridge,smul_smul]
  norm_num

end Magnets.Lee
